{-# LANGUAGE DefaultSignatures #-}

module Flex.Graph where

import Flex.Math
import Flex.Math.Category
import Flex.Math.Optics

import Data.Bool
import Data.Foldable qualified as Data
import Data.Function (const, fix, flip, ($), (&))
import Data.Functor qualified as Data
import Data.Functor.Contravariant (Op (..))
import Data.Functor.Identity
import Data.Graph qualified as Data
import Data.IntMap (IntMap)
import Data.IntMap qualified as IntMap
import Data.Kind (Constraint, Type)
import Data.List qualified as List
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Traversable qualified as Data
import Data.Tree (Tree (..))
import Data.Tuple
import Data.Type.Equality (type (~))
import GHC.Arr qualified as Array
import GHC.Err (error)
import Text.Show (Show)

--

type Vertices :: Type -> Constraint
class Vertices gr where
  type VertexIndex gr :: Type
  type Vertex gr :: Type
  vertexAt :: VertexIndex gr -> IxTraversal' (VertexIndex gr) gr (Vertex gr)

type VertexTraversal :: Type -> Type -> Constraint
class (Vertices gr) => VertexTraversal gr gr' where
  vertices :: IxTraversal (VertexIndex gr) gr gr' (Vertex gr) (Vertex gr')

--

type Darts :: Type -> Constraint
class Darts gr where
  type DartIndex gr :: Type
  type Dart gr :: Type
  dartAt :: DartIndex gr -> IxTraversal' (DartIndex gr) gr (Dart gr)

type DartTraversal :: Type -> Type -> Constraint
class (Darts gr) => DartTraversal gr gr' where
  darts :: IxTraversal (DartIndex gr) gr gr' (Dart gr) (Dart gr')

--

type Edges :: Type -> Constraint
class Edges gr where
  type EdgeIndex gr :: Type
  type Edge gr :: Type
  edgeAt :: EdgeIndex gr -> IxTraversal' (EdgeIndex gr) gr (Edge gr)

type EdgeTraversal :: Type -> Type -> Constraint
class (Edges gr) => EdgeTraversal gr gr' where
  edges :: IxTraversal (EdgeIndex gr) gr gr' (Edge gr) (Edge gr')

--

type Digraph :: Type -> Constraint
class (Vertices gr, Darts gr) => Digraph gr where
  {-# MINIMAL
    points
    , dartsByPoints
    , (outNeighboursByDart | outDarts)
    , twinDartsOf
    #-}
  points :: gr -> DartIndex gr -> (VertexIndex gr, VertexIndex gr)
  dartsByPoints :: gr -> VertexIndex gr -> VertexIndex gr -> [DartIndex gr]
  outNeighboursByDart ::
    VertexIndex gr -> IxFold (DartIndex gr, VertexIndex gr) gr (Vertex gr)
  outNeighboursByDart i pvfv gr = (outDarts i . asIndex) otherVtx gr
   where
    otherVtx d =
      let (_, j) = points gr d
       in morphism (Op \e -> gr ^?! vertexAt (snd $ points gr e)) do
            ixed pvfv (d, j) (gr ^?! vertexAt j)
  outDarts :: VertexIndex gr -> IxFold (DartIndex gr) gr (Dart gr)
  default outDarts ::
    (DartIndex gr ~ (VertexIndex gr, VertexIndex gr)) =>
    VertexIndex gr -> IxFold (DartIndex gr) gr (Dart gr)
  outDarts i pdfd gr = (outNeighbours i . asIndex) outDart gr
   where
    outDart j =
      let e = (i, j)
       in morphism (Op \u -> gr ^?! dartAt (u, j)) do
            ixed pdfd e (gr ^?! dartAt (i, j))
  twinDartsOf :: DartIndex gr -> Getter gr [DartIndex gr]

head :: (Digraph gr) => gr -> DartIndex gr -> VertexIndex gr
head = (snd .) . points

tail :: (Digraph gr) => gr -> DartIndex gr -> VertexIndex gr
tail = (fst .) . points

outNeighbours ::
  (Digraph gr) => VertexIndex gr -> IxFold (VertexIndex gr) gr (Vertex gr)
outNeighbours i = reindexed snd $ outNeighboursByDart i

bfs ::
  (Digraph gr, Ord (VertexIndex gr)) =>
  gr ->
  VertexIndex gr ->
  Set (VertexIndex gr) ->
  (Set (VertexIndex gr), Tree (VertexIndex gr))
bfs gr start = morphism (`toTree` start) . bfs' [start]
 where
  toTree m = fix \rec s -> Node s (morphism rec (Map.findWithDefault [] s m))
  neighs v = gr ^.. outNeighbours v . asIndex
  visit v (remaining, m) =
    let ns = filter (`Set.member` remaining) (neighs v)
     in (foldr Set.delete remaining ns, Map.insert v ns m)
  bfs' level remaining = foldr visit (remaining, Map.empty) level

--

type BidirGraph :: Type -> Constraint
class (Digraph gr, Edges gr) => BidirGraph gr where
  twin :: DartIndex gr -> Getter gr (DartIndex gr)
  positiveDart :: gr -> EdgeIndex gr -> DartIndex gr

--

type Graph :: Type -> Constraint
class (BidirGraph gr) => Graph gr where
  neighbours :: VertexIndex gr -> IxFold (VertexIndex gr) gr (Vertex gr)
  neighbours v = reindexed snd (neighboursByEdge v)
  neighboursByEdge ::
    VertexIndex gr -> IxFold (EdgeIndex gr, VertexIndex gr) gr (Vertex gr)
  incidentEdges :: VertexIndex gr -> IxFold (EdgeIndex gr) gr (Edge gr)

type ConstructableGraph :: Type -> Constraint
class (Graph gr) => ConstructableGraph gr where
  fromAdjacencies ::
    (Traversable t, Traversable h) =>
    t (VertexIndex gr, Vertex gr, h (VertexIndex gr, Edge gr)) -> gr
  ifromAdjacencies ::
    ( IxTraversable (VertexIndex gr) t
    , IxTraversable (VertexIndex gr) h
    ) =>
    t (Vertex gr, h (Edge gr)) -> gr

--

type Adjacents :: Type -> Type -> Type
data Adjacents e v
  = Adjacents
  { current :: !v
  , outgoing :: IntMap e
  }
  deriving (Eq, Ord, Show, Data.Functor, Data.Foldable, Data.Traversable)

instance Morphisms (->) (->) (Adjacents e) where
  morphism :: (v -> v') -> Adjacents e v -> Adjacents e v'
  morphism v_v' (Adjacents v e) = Adjacents (v_v' v) e

instance Folds (->) (->) (Adjacents e) where
  foldWith :: (Monoid z) => (v -> z) -> Adjacents e v -> z
  foldWith v_z (Adjacents v _) = v_z v

instance Traversals (->) (->) (Adjacents e) where
  traverse ::
    (Applicative g) =>
    (v -> g v') -> Adjacents e v -> g (Adjacents e v')
  traverse v_gv' (Adjacents v e) =
    morphism (`Adjacents` e) (v_gv' v)

instance Morphisms (Ix ()) (->) (Adjacents e) where
  morphism :: Ix () v v' -> Adjacents e v -> Adjacents e v'
  morphism (Ix u_v_v') (Adjacents v e) = Adjacents (u_v_v' () v) e

instance Folds (Ix ()) (->) (Adjacents e) where
  foldWith :: (Monoid z) => Ix () v z -> Adjacents e v -> z
  foldWith (Ix u_v_z) (Adjacents v _) = u_v_z () v

instance Traversals (Ix ()) (->) (Adjacents e) where
  traverse ::
    (Applicative g) =>
    Ix () v (g v') -> Adjacents e v -> g (Adjacents e v')
  traverse (Ix u_v_gv') (Adjacents v e) =
    morphism (`Adjacents` e) (u_v_gv' () v)

instance Morphisms (->) (-->) Adjacents where
  morphism :: (e -> e') -> Adjacents e --> Adjacents e'
  morphism e_e' =
    Transform \(Adjacents v e) -> Adjacents v (morphism e_e' e)

instance Foldable2 Adjacents where
  foldWith2 ::
    (Monoid z) =>
    (e -> z) -> (v -> z) -> Adjacents e v -> z
  foldWith2 e_z v_z (Adjacents v e) = v_z v <> foldWith e_z e

instance Traversable2 Adjacents where
  traverse2 ::
    (Applicative g) =>
    (e -> g e') -> (v -> g v') -> Adjacents e v -> g (Adjacents e' v')
  traverse2 e_ge' v_gv' (Adjacents v e) =
    liftA2
      Adjacents
      (v_gv' v)
      (traverse e_ge' e)

instance (Semigroup v, Semigroup e) => Semigroup (Adjacents e v) where
  (<>) :: Adjacents e v -> Adjacents e v -> Adjacents e v
  Adjacents v es <> Adjacents v' es' = Adjacents (v <> v') (IntMap.unionWith (<>) es es')

instance (Monoid v, Semigroup e) => Monoid (Adjacents e v) where
  mempty :: Adjacents e v
  mempty = Adjacents mempty IntMap.empty

currentL :: Lens (Adjacents e v) (Adjacents e v') v v'
currentL f (Adjacents v es) = morphism (`Adjacents` es) (f v)

outgoingL :: Lens (Adjacents e v) (Adjacents e' v) (IntMap e) (IntMap e')
outgoingL f (Adjacents v es) = morphism (Adjacents v) (f es)

type Adjacencies :: Type -> Type -> Type
newtype Adjacencies e v
  = Adjacencies {getAdjacencies :: IntMap (Adjacents e v)}
  deriving (Eq, Ord, Show, Data.Functor, Data.Foldable, Data.Traversable)

instance Morphisms (->) (->) (Adjacencies e) where
  morphism :: forall v v'. (v -> v') -> Adjacencies e v -> Adjacencies e v'
  morphism v_v' (Adjacencies im) = Adjacencies do
    morphism
      (morphism v_v' :: Adjacents e v -> Adjacents e v')
      im

instance Folds (->) (->) (Adjacencies e) where
  foldWith :: forall v z. (Monoid z) => (v -> z) -> Adjacencies e v -> z
  foldWith v_z (Adjacencies im) =
    foldWith (foldWith v_z :: Adjacents e v -> z) im

instance Traversals (->) (->) (Adjacencies e) where
  traverse ::
    forall g v v'.
    (Applicative g) =>
    (v -> g v') -> Adjacencies e v -> g (Adjacencies e v')
  traverse v_gv' (Adjacencies im) = morphism Adjacencies do
    traverse
      (traverse v_gv' :: Adjacents e v -> g (Adjacents e v'))
      im

instance Morphisms (Ix Int) (->) (Adjacencies e) where
  morphism :: Ix Int v v' -> Adjacencies e v -> Adjacencies e v'
  morphism (Ix i_v_v') (Adjacencies im) =
    Adjacencies (morphism (Ix (morphism . i_v_v')) im)

instance Folds (Ix Int) (->) (Adjacencies e) where
  foldWith :: (Monoid z) => Ix Int v z -> Adjacencies e v -> z
  foldWith (Ix i_v_z) (Adjacencies im) =
    foldWith (Ix (foldWith . i_v_z)) im

instance Traversals (Ix Int) (->) (Adjacencies e) where
  traverse ::
    (Applicative g) =>
    Ix Int v (g v') -> Adjacencies e v -> g (Adjacencies e v')
  traverse (Ix i_v_gv') (Adjacencies im) = morphism Adjacencies do
    traverse (Ix (traverse . i_v_gv')) im

instance Morphisms (->) (-->) Adjacencies where
  morphism :: forall e e'. (e -> e') -> Adjacencies e --> Adjacencies e'
  morphism e_e' = Transform \(Adjacencies im) -> Adjacencies do
    morphism
      (transform (morphism e_e' :: Adjacents e --> Adjacents e'))
      im

instance Foldable2 Adjacencies where
  foldWith2 :: (Monoid z) => (e -> z) -> (v -> z) -> Adjacencies e v -> z
  foldWith2 e_z v_z (Adjacencies im) =
    foldWith (foldWith2 e_z v_z) im

instance Traversable2 Adjacencies where
  traverse2 ::
    (Applicative g) =>
    (e -> g e') -> (v -> g v') -> Adjacencies e v -> g (Adjacencies e' v')
  traverse2 e_ge' v_gv' (Adjacencies im) = morphism Adjacencies do
    traverse (traverse2 e_ge' v_gv') im

instance (Semigroup v, Semigroup e) => Semigroup (Adjacencies e v) where
  (<>) :: Adjacencies e v -> Adjacencies e v -> Adjacencies e v
  Adjacencies m <> Adjacencies m' = Adjacencies (IntMap.unionWith (<>) m m')

instance (Monoid v, Semigroup e) => Monoid (Adjacencies e v) where
  mempty :: Adjacencies e v
  mempty = Adjacencies IntMap.empty

adjacentsOf :: Int -> IxTraversal' Int (Adjacencies e v) (Adjacents e v)
adjacentsOf vi = iso getAdjacencies Adjacencies .> iindex vi

instance Vertices (Adjacencies e v) where
  type VertexIndex (Adjacencies e v) = Int
  type Vertex (Adjacencies e v) = v
  vertexAt :: Int -> IxTraversal' Int (Adjacencies e v) v
  vertexAt i = adjacentsOf i <. currentL

instance VertexTraversal (Adjacencies e v) (Adjacencies e v') where
  vertices :: IxTraversal Int (Adjacencies e v) (Adjacencies e v') v v'
  vertices = conjoined traverse (traverse . Ix @Int . ixed)

instance Darts (Adjacencies e v) where
  type DartIndex (Adjacencies e v) = (Int, Int)
  type Dart (Adjacencies e v) = e
  dartAt ::
    (Int, Int) -> IxTraversal' (Int, Int) (Adjacencies e v) e
  dartAt (i, j) = adjacentsOf i <.> outgoingL .> iindex j

instance DartTraversal (Adjacencies e v) (Adjacencies e' v) where
  darts :: IxTraversal (Int, Int) (Adjacencies e v) (Adjacencies e' v) e e'
  darts pefe' (Adjacencies im) = morphism Adjacencies do
    itraverse
      ( \i (Adjacents v e) -> morphism (Adjacents v) do
          itraverse (\j -> ixed @(Int, Int) pefe' (i, j)) e
      )
      im

instance Digraph (Adjacencies e v) where
  points ::
    Adjacencies e v ->
    DartIndex (Adjacencies e v) ->
    (VertexIndex (Adjacencies e v), VertexIndex (Adjacencies e v))
  points _ = id
  dartsByPoints ::
    Adjacencies e v ->
    VertexIndex (Adjacencies e v) ->
    VertexIndex (Adjacencies e v) ->
    [DartIndex (Adjacencies e v)]
  dartsByPoints (Adjacencies m) i j = maybeToList do
    Adjacents _ es <- IntMap.lookup i m
    _ <- IntMap.lookup j es
    pure (i, j)
  outNeighboursByDart ::
    Int -> IxFold ((Int, Int), Int) (Adjacencies e v) v
  outNeighboursByDart vi = conjoined
    do
      folding \adj ->
        adj
          ^.. incidentEdges' vi
          . asIndex
          . to \vj -> adj ^?! vertexAt vj
    do
      ifolding \adj ->
        adj
          ^.. incidentEdges' vi
          . asIndex
          . to \vj -> (((vi, vj), vj), adj ^?! vertexAt vj)
  outDarts :: Int -> IxFold (Int, Int) (Adjacencies e v) e
  outDarts i f (Adjacencies m) = morphism Adjacencies do
    flip (at i) m \case
      Nothing -> pure Nothing
      Just (Adjacents v es) -> morphism (Just . Adjacents v) do
        traverse (Ix \j -> ixed @(Int, Int) f (i, j)) es
  twinDartsOf ::
    DartIndex (Adjacencies e v) ->
    Getter (Adjacencies e v) [DartIndex (Adjacencies e v)]
  twinDartsOf (i, j) = to \(Adjacencies m) -> maybeToList do
    Adjacents _ es <- IntMap.lookup j m
    _ <- IntMap.lookup i es
    pure (j, i)

instance Edges (Adjacencies e v) where
  type EdgeIndex (Adjacencies e v) = (Int, Int)
  type Edge (Adjacencies e v) = e
  edgeAt ::
    (Int, Int) -> IxTraversal' (Int, Int) (Adjacencies e v) e
  edgeAt = dartAt

instance EdgeTraversal (Adjacencies e v) (Adjacencies e' v) where
  edges :: IxTraversal (Int, Int) (Adjacencies e v) (Adjacencies e' v) e e'
  edges peFe' = morphism linkNegatives . darts (Ix h)
   where
    h (i, j) x
      | i <= j = Just `morphism` ixed peFe' (i, j) x
      | otherwise = pure Nothing
    linkNegatives :: Adjacencies (Maybe e') v -> Adjacencies e' v
    linkNegatives adj =
      adj
        & darts %@~ \(i, j) e ->
          Identity
            if i <= j
              then fromMaybe (error "linkNegatives: no edge") e
              else fromMaybe (error "linkNegatives: no edge") (adj ^?! dartAt (j, i))

instance BidirGraph (Adjacencies e v) where
  twin :: (Int, Int) -> Getter (Adjacencies e v) (Int, Int)
  twin (i, j) = to $ const (j, i)
  positiveDart :: Adjacencies e v -> (Int, Int) -> (Int, Int)
  positiveDart _ (i, j)
    | i <= j = (i, j)
    | otherwise = (j, i)

incidentEdges' :: Int -> IxTraversal' Int (Adjacencies e v) e
incidentEdges' vi = adjacentsOf vi .> outgoingL .> itraversed @Int

instance Graph (Adjacencies e v) where
  incidentEdges ::
    VertexIndex (Adjacencies e v) ->
    IxFold
      (EdgeIndex (Adjacencies e v))
      (Adjacencies e v)
      (Edge (Adjacencies e v))
  incidentEdges vi = reindexed (vi,) (incidentEdges' vi)
  neighboursByEdge ::
    VertexIndex (Adjacencies e v) ->
    IxFold
      (EdgeIndex (Adjacencies e v), VertexIndex (Adjacencies e v))
      (Adjacencies e v)
      (Vertex (Adjacencies e v))
  neighboursByEdge = outNeighboursByDart

instance ConstructableGraph (Adjacencies e v) where
  fromAdjacencies ::
    (Traversable t, Traversable h) =>
    t (Int, v, h (Int, e)) -> Adjacencies e v
  fromAdjacencies =
    Adjacencies . foldWith \(i, v, es) ->
      IntMap.singleton i (Adjacents v (foldWith (uncurry IntMap.singleton) es))
  ifromAdjacencies ::
    (IxTraversable Int t, IxTraversable Int h) =>
    t (v, h e) -> Adjacencies e v
  ifromAdjacencies =
    Adjacencies . ifoldWith \i (v, es) ->
      IntMap.singleton i (Adjacents v (ifoldWith IntMap.singleton es))

adjacencies :: IntMap (v, IntMap e) -> Adjacencies e v
adjacencies = Adjacencies . morphism (uncurry Adjacents)

adjacencies' :: IntMap (IntMap e) -> Adjacencies e ()
adjacencies' = Adjacencies . morphism (Adjacents ())

--

type IAdjacents :: Type -> Type -> Type -> Type
data IAdjacents i e v = IAdjacents
  { current :: !v
  , outgoing :: Map i e
  }
  deriving (Eq, Ord, Show, Data.Functor, Data.Foldable, Data.Traversable)

instance Morphisms (->) (->) (IAdjacents i e) where
  morphism :: (v -> v') -> IAdjacents i e v -> IAdjacents i e v'
  morphism v_v' (IAdjacents v e) = IAdjacents (v_v' v) e

instance Folds (->) (->) (IAdjacents i e) where
  foldWith :: (Monoid z) => (v -> z) -> IAdjacents i e v -> z
  foldWith v_z (IAdjacents v _) = v_z v

instance Traversals (->) (->) (IAdjacents i e) where
  traverse ::
    (Applicative g) =>
    (v -> g v') -> IAdjacents i e v -> g (IAdjacents i e v')
  traverse v_gv' (IAdjacents v e) =
    morphism (`IAdjacents` e) (v_gv' v)

instance Morphisms (Ix ()) (->) (IAdjacents i e) where
  morphism :: Ix () v v' -> IAdjacents i e v -> IAdjacents i e v'
  morphism (Ix u_v_v') (IAdjacents v e) = IAdjacents (u_v_v' () v) e

instance Folds (Ix ()) (->) (IAdjacents i e) where
  foldWith :: (Monoid z) => Ix () v z -> IAdjacents i e v -> z
  foldWith (Ix u_v_z) (IAdjacents v _) = u_v_z () v

instance Traversals (Ix ()) (->) (IAdjacents i e) where
  traverse ::
    (Applicative g) =>
    Ix () v (g v') -> IAdjacents i e v -> g (IAdjacents i e v')
  traverse (Ix u_v_gv') (IAdjacents v e) =
    morphism (`IAdjacents` e) (u_v_gv' () v)

instance Morphisms (->) (-->) (IAdjacents i) where
  morphism :: (e -> e') -> IAdjacents i e --> IAdjacents i e'
  morphism e_e' =
    Transform \(IAdjacents v e) -> IAdjacents v (morphism e_e' e)

instance Foldable2 (IAdjacents i) where
  foldWith2 ::
    (Monoid z) =>
    (e -> z) -> (v -> z) -> IAdjacents i e v -> z
  foldWith2 e_z v_z (IAdjacents v e) = v_z v <> foldWith e_z e

instance Traversable2 (IAdjacents i) where
  traverse2 ::
    (Applicative g) =>
    (e -> g e') -> (v -> g v') -> IAdjacents i e v -> g (IAdjacents i e' v')
  traverse2 e_ge' v_gv' (IAdjacents v e) =
    liftA2
      IAdjacents
      (v_gv' v)
      (traverse e_ge' e)

instance (Ord i, Semigroup v, Semigroup e) => Semigroup (IAdjacents i e v) where
  (<>) :: IAdjacents i e v -> IAdjacents i e v -> IAdjacents i e v
  IAdjacents v es <> IAdjacents v' es' = IAdjacents (v <> v') (Map.unionWith (<>) es es')

instance (Ord i, Monoid v, Semigroup e) => Monoid (IAdjacents i e v) where
  mempty :: IAdjacents i e v
  mempty = IAdjacents mempty Map.empty

icurrentL :: Lens (IAdjacents i e v) (IAdjacents i e v') v v'
icurrentL f (IAdjacents v es) = morphism (`IAdjacents` es) (f v)

ioutgoingL :: Lens (IAdjacents i e v) (IAdjacents i e' v) (Map i e) (Map i e')
ioutgoingL f (IAdjacents v es) = morphism (IAdjacents v) (f es)

type IAdjacencies :: Type -> Type -> Type -> Type
newtype IAdjacencies i e v = IAdjacencies {getIAdjacencies :: Map i (IAdjacents i e v)}
  deriving (Eq, Ord, Show, Data.Functor, Data.Foldable, Data.Traversable)

instance Morphisms (->) (->) (IAdjacencies i e) where
  morphism :: forall v v'. (v -> v') -> IAdjacencies i e v -> IAdjacencies i e v'
  morphism v_v' (IAdjacencies im) = IAdjacencies do
    morphism
      (morphism v_v' :: IAdjacents i e v -> IAdjacents i e v')
      im

instance Folds (->) (->) (IAdjacencies i e) where
  foldWith :: forall v z. (Monoid z) => (v -> z) -> IAdjacencies i e v -> z
  foldWith v_z (IAdjacencies im) =
    foldWith (foldWith v_z :: IAdjacents i e v -> z) im

instance Traversals (->) (->) (IAdjacencies i e) where
  traverse ::
    forall g v v'.
    (Applicative g) =>
    (v -> g v') -> IAdjacencies i e v -> g (IAdjacencies i e v')
  traverse v_gv' (IAdjacencies im) = morphism IAdjacencies do
    traverse
      (traverse v_gv' :: IAdjacents i e v -> g (IAdjacents i e v'))
      im

instance Morphisms (Ix i) (->) (IAdjacencies i e) where
  morphism :: Ix i v v' -> IAdjacencies i e v -> IAdjacencies i e v'
  morphism (Ix i_v_v') (IAdjacencies m) =
    IAdjacencies (morphism (Ix (morphism . i_v_v')) m)

instance Folds (Ix i) (->) (IAdjacencies i e) where
  foldWith :: (Monoid z) => Ix i v z -> IAdjacencies i e v -> z
  foldWith (Ix i_v_z) (IAdjacencies m) =
    foldWith (Ix (foldWith . i_v_z)) m

instance Traversals (Ix i) (->) (IAdjacencies i e) where
  traverse ::
    (Applicative g) =>
    Ix i v (g v') -> IAdjacencies i e v -> g (IAdjacencies i e v')
  traverse (Ix i_v_gv') (IAdjacencies m) = morphism IAdjacencies do
    traverse (Ix (traverse . i_v_gv')) m

instance Morphisms (->) (-->) (IAdjacencies i) where
  morphism :: forall e e'. (e -> e') -> IAdjacencies i e --> IAdjacencies i e'
  morphism e_e' = Transform \(IAdjacencies m) -> IAdjacencies do
    morphism
      (transform (morphism e_e' :: IAdjacents i e --> IAdjacents i e'))
      m

instance Foldable2 (IAdjacencies i) where
  foldWith2 :: (Monoid z) => (e -> z) -> (v -> z) -> IAdjacencies i e v -> z
  foldWith2 e_z v_z (IAdjacencies im) =
    foldWith (foldWith2 e_z v_z) im

instance Traversable2 (IAdjacencies i) where
  traverse2 ::
    (Applicative g) =>
    (e -> g e') -> (v -> g v') -> IAdjacencies i e v -> g (IAdjacencies i e' v')
  traverse2 e_ge' v_gv' (IAdjacencies im) = morphism IAdjacencies do
    traverse (traverse2 e_ge' v_gv') im

instance (Ord i, Semigroup v, Semigroup e) => Semigroup (IAdjacencies i e v) where
  (<>) :: IAdjacencies i e v -> IAdjacencies i e v -> IAdjacencies i e v
  IAdjacencies m <> IAdjacencies m' = IAdjacencies (Map.unionWith (<>) m m')

instance (Ord i, Monoid v, Semigroup e) => Monoid (IAdjacencies i e v) where
  mempty :: IAdjacencies i e v
  mempty = IAdjacencies Map.empty

iadjacentsOf ::
  (Ord i) => i -> IxTraversal' i (IAdjacencies i e v) (IAdjacents i e v)
iadjacentsOf i = iso getIAdjacencies IAdjacencies .> iindex i

instance (Ord i) => Vertices (IAdjacencies i e v) where
  type VertexIndex (IAdjacencies i e v) = i
  type Vertex (IAdjacencies i e v) = v
  vertexAt :: (Ord i) => i -> IxTraversal' i (IAdjacencies i e v) v
  vertexAt i = iadjacentsOf i <. icurrentL

instance (Ord i) => VertexTraversal (IAdjacencies i e v) (IAdjacencies i e v') where
  vertices ::
    (Ord i) =>
    IxTraversal i (IAdjacencies i e v) (IAdjacencies i e v') v v'
  vertices = conjoined traverse (traverse . Ix @i . ixed)

instance (Ord i) => Darts (IAdjacencies i e v) where
  type DartIndex (IAdjacencies i e v) = (i, i)
  type Dart (IAdjacencies i e v) = e
  dartAt :: (Ord i) => (i, i) -> IxTraversal' (i, i) (IAdjacencies i e v) e
  dartAt (i, j) = iadjacentsOf i <.> ioutgoingL .> iindex j

instance (Ord i) => DartTraversal (IAdjacencies i e v) (IAdjacencies i e' v) where
  darts :: IxTraversal (i, i) (IAdjacencies i e v) (IAdjacencies i e' v) e e'
  darts pefe' (IAdjacencies m) = morphism IAdjacencies do
    itraverse
      ( \i (IAdjacents v e) -> morphism (IAdjacents v) do
          itraverse (\j -> ixed @(i, i) pefe' (i, j)) e
      )
      m

iincidentEdges' ::
  forall i e v. (Ord i) => i -> IxTraversal' i (IAdjacencies i e v) e
iincidentEdges' i = iadjacentsOf i . ioutgoingL . itraversed @i

instance (Ord i) => Digraph (IAdjacencies i e v) where
  points ::
    (Ord i) =>
    IAdjacencies i e v ->
    DartIndex (IAdjacencies i e v) ->
    ( VertexIndex (IAdjacencies i e v)
    , VertexIndex (IAdjacencies i e v)
    )
  points _ = id
  dartsByPoints ::
    (Ord i) =>
    IAdjacencies i e v ->
    VertexIndex (IAdjacencies i e v) ->
    VertexIndex (IAdjacencies i e v) ->
    [DartIndex (IAdjacencies i e v)]
  dartsByPoints (IAdjacencies m) i j = maybeToList do
    IAdjacents _ es <- Map.lookup i m
    _ <- Map.lookup j es
    pure (i, j)
  outNeighboursByDart ::
    (Ord i) =>
    VertexIndex (IAdjacencies i e v) ->
    IxFold
      (DartIndex (IAdjacencies i e v), VertexIndex (IAdjacencies i e v))
      (IAdjacencies i e v)
      (Vertex (IAdjacencies i e v))
  outNeighboursByDart vi = conjoined
    do
      folding \adj ->
        adj
          ^.. iincidentEdges' vi
          . asIndex
          . to \vj -> adj ^?! vertexAt vj
    do
      ifolding \adj ->
        adj
          ^.. iincidentEdges' vi
          . asIndex
          . to \vj -> (((vi, vj), vj), adj ^?! vertexAt vj)
  outDarts ::
    (Ord i) =>
    VertexIndex (IAdjacencies i e v) ->
    IxFold
      (DartIndex (IAdjacencies i e v))
      (IAdjacencies i e v)
      (Dart (IAdjacencies i e v))
  outDarts i f (IAdjacencies m) = morphism IAdjacencies do
    flip (at i) m \case
      Nothing -> pure Nothing
      Just (IAdjacents v es) -> morphism (Just . IAdjacents v) do
        traverse (Ix \j -> ixed @(i, i) f (i, j)) es
  twinDartsOf ::
    (Ord i) =>
    DartIndex (IAdjacencies i e v) ->
    Getter
      (IAdjacencies i e v)
      [DartIndex (IAdjacencies i e v)]
  twinDartsOf (i, j) = to \(IAdjacencies m) -> maybeToList do
    IAdjacents _ es <- Map.lookup j m
    _ <- Map.lookup i es
    pure (j, i)

instance (Ord i) => Edges (IAdjacencies i e v) where
  type EdgeIndex (IAdjacencies i e v) = (i, i)
  type Edge (IAdjacencies i e v) = e
  edgeAt :: (Ord i) => (i, i) -> IxTraversal' (i, i) (IAdjacencies i e v) e
  edgeAt = dartAt

instance (Ord i) => EdgeTraversal (IAdjacencies i e v) (IAdjacencies i e' v) where
  edges ::
    (Ord i) =>
    IxTraversal (i, i) (IAdjacencies i e v) (IAdjacencies i e' v) e e'
  edges peFe' = morphism linkNegatives . darts (Ix h)
   where
    h (i, j) x
      | i <= j = Just `morphism` ixed peFe' (i, j) x
      | otherwise = pure Nothing
    linkNegatives :: IAdjacencies i (Maybe e') v -> IAdjacencies i e' v
    linkNegatives adj =
      adj
        & darts %@~ \(i, j) e ->
          Identity
            if i <= j
              then fromMaybe (error "linkNegatives: no edge") e
              else fromMaybe (error "linkNegatives: no edge") (adj ^?! dartAt (j, i))

instance (Ord i) => BidirGraph (IAdjacencies i e v) where
  twin ::
    (Ord i) =>
    DartIndex (IAdjacencies i e v) ->
    Getter (IAdjacencies i e v) (DartIndex (IAdjacencies i e v))
  twin (i, j) = to $ const (j, i)
  positiveDart ::
    (Ord i) =>
    IAdjacencies i e v ->
    EdgeIndex (IAdjacencies i e v) ->
    DartIndex (IAdjacencies i e v)
  positiveDart _ (i, j)
    | i <= j = (i, j)
    | otherwise = (j, i)

instance (Ord i) => Graph (IAdjacencies i e v) where
  neighboursByEdge ::
    (Ord i) =>
    VertexIndex (IAdjacencies i e v) ->
    IxFold
      (EdgeIndex (IAdjacencies i e v), VertexIndex (IAdjacencies i e v))
      (IAdjacencies i e v)
      (Vertex (IAdjacencies i e v))
  neighboursByEdge = outNeighboursByDart
  incidentEdges ::
    (Ord i) =>
    VertexIndex (IAdjacencies i e v) ->
    IxFold
      (EdgeIndex (IAdjacencies i e v))
      (IAdjacencies i e v)
      (Edge (IAdjacencies i e v))
  incidentEdges i = reindexed (i,) (iincidentEdges' i)

instance (Ord i) => ConstructableGraph (IAdjacencies i e v) where
  fromAdjacencies ::
    (Traversable t, Traversable h) =>
    t (i, v, h (i, e)) -> IAdjacencies i e v
  fromAdjacencies =
    IAdjacencies . foldWith \(i, v, es) ->
      Map.singleton i (IAdjacents v (foldWith (uncurry Map.singleton) es))
  ifromAdjacencies ::
    (IxTraversable i t, IxTraversable i h) =>
    t (v, h e) -> IAdjacencies i e v
  ifromAdjacencies =
    IAdjacencies . ifoldWith \i (v, es) ->
      Map.singleton i (IAdjacents v (ifoldWith Map.singleton es))

iadjacencies :: Map i (v, Map i e) -> IAdjacencies i e v
iadjacencies = IAdjacencies . morphism (uncurry IAdjacents)

iadjacencies' :: Map i (Map i e) -> IAdjacencies i e ()
iadjacencies' = IAdjacencies . morphism (IAdjacents ())

--

instance Vertices Data.Graph where
  type VertexIndex Data.Graph = Int
  type Vertex Data.Graph = ()
  vertexAt :: Int -> IxTraversal' Int Data.Graph ()
  vertexAt i = iindex i <. united

instance VertexTraversal Data.Graph Data.Graph where
  vertices :: IxTraversal' Int Data.Graph ()
  vertices = itraversed @Int <. lens (const ()) const

instance Darts Data.Graph where
  type DartIndex Data.Graph = (Int, Int)
  type Dart Data.Graph = ()
  dartAt :: (Int, Int) -> IxTraversal' (Int, Int) Data.Graph ()
  dartAt (i, j) = iindex i <.> (traversed . filtered (== j)) .> selfIndex <. united

instance DartTraversal Data.Graph Data.Graph where
  darts :: IxTraversal' (Int, Int) Data.Graph ()
  darts = itraversed @Int <.> traversed .> selfIndex <. united

instance Edges Data.Graph where
  type EdgeIndex Data.Graph = (Int, Int)
  type Edge Data.Graph = ()
  edgeAt :: (Int, Int) -> IxTraversal' (Int, Int) Data.Graph ()
  edgeAt = dartAt

instance EdgeTraversal Data.Graph Data.Graph where
  edges :: IxTraversal' (Int, Int) Data.Graph ()
  edges = darts . ifiltered \(i, j) _ -> i <= j

instance Digraph Data.Graph where
  points :: Data.Graph -> (Int, Int) -> (Int, Int)
  points _ = id
  dartsByPoints :: Data.Graph -> Int -> Int -> [(Int, Int)]
  dartsByPoints g i j = maybeToList $ morphism (i,) (List.find (j ==) (g Array.! i))
  outNeighboursByDart :: Int -> IxFold ((Int, Int), Int) Data.Graph ()
  outNeighboursByDart i = reindexed (\j -> ((i, j), j)) do
    iindex i .> traverse @(->) @(->) .> selfIndex <. united
  outDarts :: Int -> IxFold (Int, Int) Data.Graph ()
  outDarts i puFu g =
    (outNeighbours i . asIndex)
      ( \j ->
          morphism
            (Op \j' -> g ^?! dartAt (i, j'))
            (ixed puFu (i, j) (g ^?! dartAt (i, j)))
      )
      g
  twinDartsOf :: (Int, Int) -> Getter Data.Graph [(Int, Int)]
  twinDartsOf (i, j) = to \g -> dartsByPoints g j i

instance BidirGraph Data.Graph where
  twin :: (Int, Int) -> Getter Data.Graph (Int, Int)
  twin (i, j) = to (const (j, i))
  positiveDart :: Data.Graph -> (Int, Int) -> (Int, Int)
  positiveDart _ (i, j)
    | i <= j = (i, j)
    | otherwise = (j, i)

instance Graph Data.Graph where
  neighboursByEdge :: Int -> IxFold ((Int, Int), Int) Data.Graph ()
  neighboursByEdge = outNeighboursByDart
  incidentEdges :: Int -> IxFold (Int, Int) Data.Graph ()
  incidentEdges i = reindexed (i,) (neighbours i)

instance ConstructableGraph Data.Graph where
  fromAdjacencies ::
    (Traversable t, Traversable h) =>
    t (Int, (), h (Int, ())) -> Data.Graph
  fromAdjacencies as = Data.buildG (0, n) ds
   where
    ds =
      foldWith pure as >>= \(i, (), ns) -> flip morphism (foldWith pure ns) \(j, ()) -> (i, j)
    n = foldl (\a (i, j) -> max a (max i j)) 0 ds
  ifromAdjacencies ::
    (IxTraversable Int t, IxTraversable Int h) =>
    t ((), h ()) -> Data.Graph
  ifromAdjacencies as = Data.buildG (0, n) ds
   where
    (>>==) = (join .) . flip morphism
    ds =
      foldWith pure as >>== Ix \i ((), ns) -> morphism (Ix \j () -> (i, j)) (foldWith pure ns)
    n = foldl (\a (i, j) -> max a (max i j)) 0 ds

graphFromSet :: Set (Int, Int) -> Data.Graph
graphFromSet s = fromAdjacencies $ foldWith (\(i, j) -> [(i, (), [(j, ())])]) s

--

type Multigraph :: Type -> Type -> Type
newtype Multigraph e v = Multigraph {getMultigraph :: Adjacencies [e] v}
  deriving (Eq, Ord, Show, Data.Functor, Data.Foldable, Data.Traversable)

instance Morphisms (->) (->) (Multigraph e) where
  morphism :: (v -> v') -> Multigraph e v -> Multigraph e v'
  morphism v_v' (Multigraph adj) = Multigraph (morphism v_v' adj)

instance Folds (->) (->) (Multigraph e) where
  foldWith :: (Monoid z) => (x -> z) -> Multigraph e x -> z
  foldWith v_z (Multigraph adj) = foldWith v_z adj

instance Traversals (->) (->) (Multigraph e) where
  traverse ::
    (Applicative g) => (v -> g v') -> Multigraph e v -> g (Multigraph e v')
  traverse v_gv' (Multigraph adj) = morphism Multigraph do
    traverse v_gv' adj

instance Morphisms (Ix Int) (->) (Multigraph e) where
  morphism :: Ix Int v v' -> Multigraph e v -> Multigraph e v'
  morphism (Ix i_v_v') (Multigraph adj) = Multigraph (morphism (Ix i_v_v') adj)

instance Folds (Ix Int) (->) (Multigraph e) where
  foldWith :: (Monoid z) => Ix Int v z -> Multigraph e v -> z
  foldWith (Ix i_v_z) (Multigraph adj) = foldWith (Ix i_v_z) adj

instance Traversals (Ix Int) (->) (Multigraph e) where
  traverse ::
    (Applicative g) => Ix Int v (g v') -> Multigraph e v -> g (Multigraph e v')
  traverse (Ix i_v_gv') (Multigraph adj) = morphism Multigraph do
    traverse (Ix i_v_gv') adj

instance Morphisms (->) (-->) Multigraph where
  morphism :: forall e e'. (e -> e') -> Multigraph e --> Multigraph e'
  morphism e_e' = Transform \(Multigraph adj) ->
    Multigraph
      ( transform
          ( morphism (morphism e_e' :: [e] -> [e']) ::
              Transform (->) (->) (Adjacencies [e]) (Adjacencies [e'])
          )
          adj
      )

instance Foldable2 Multigraph where
  foldWith2 :: (Monoid z) => (e -> z) -> (v -> z) -> Multigraph e v -> z
  foldWith2 e_z v_z (Multigraph adj) = foldWith2 (foldWith e_z) v_z adj

instance Traversable2 Multigraph where
  traverse2 ::
    (Applicative g) =>
    (e -> g e') -> (v -> g v') -> Multigraph e v -> g (Multigraph e' v')
  traverse2 e_ge' v_gv' (Multigraph adj) = morphism Multigraph do
    traverse2 (traverse e_ge') v_gv' adj

instance Vertices (Multigraph e v) where
  type VertexIndex (Multigraph e v) = Int
  type Vertex (Multigraph e v) = v
  vertexAt :: Int -> IxTraversal' Int (Multigraph e v) v
  vertexAt i = iso getMultigraph Multigraph .> adjacentsOf i <. currentL

instance VertexTraversal (Multigraph e v) (Multigraph e v') where
  vertices :: IxTraversal Int (Multigraph e v) (Multigraph e v') v v'
  vertices = conjoined traverse (traverse . Ix @Int . ixed)

instance Darts (Multigraph e v) where
  type DartIndex (Multigraph e v) = ((Int, Int), Natural)
  type Dart (Multigraph e v) = e
  dartAt ::
    ((Int, Int), Natural) ->
    IxTraversal' ((Int, Int), Natural) (Multigraph e v) e
  dartAt ((i, j), k) = iso getMultigraph Multigraph .> dartAt (i, j) <.> iindex k

instance DartTraversal (Multigraph e v) (Multigraph e' v) where
  darts ::
    IxTraversal
      ((Int, Int), Natural)
      (Multigraph e v)
      (Multigraph e' v)
      e
      e'
  darts = iso getMultigraph Multigraph .> darts <.> traversed

multiincidents' :: Int -> IxTraversal' Int (Multigraph e v) [e]
multiincidents' vi = iso getMultigraph Multigraph . adjacentsOf vi . outgoingL . itraversed @Int

imultiincidents' ::
  Int -> IxTraversal' (Int, Natural) (Multigraph e v) e
imultiincidents' vi =
  iso getMultigraph Multigraph
    .> adjacentsOf vi
    .> outgoingL
    .> itraversed @Int
    <.> traversed

instance Digraph (Multigraph e v) where
  points ::
    Multigraph e v ->
    DartIndex (Multigraph e v) ->
    (VertexIndex (Multigraph e v), VertexIndex (Multigraph e v))
  points _ = fst
  dartsByPoints ::
    Multigraph e v ->
    VertexIndex (Multigraph e v) ->
    VertexIndex (Multigraph e v) ->
    [DartIndex (Multigraph e v)]
  dartsByPoints (Multigraph (Adjacencies adj)) i j = do
    Adjacents _ es <- maybeToList (IntMap.lookup i adj)
    js <- maybeToList (IntMap.lookup j es)
    flip morphism js $ Ix \k _ -> ((i, j), k)
  outNeighboursByDart ::
    VertexIndex (Multigraph e v) ->
    IxFold
      (DartIndex (Multigraph e v), VertexIndex (Multigraph e v))
      (Multigraph e v)
      (Vertex (Multigraph e v))
  outNeighboursByDart i = conjoined
    do
      folding \adj ->
        adj ^.. multiincidents' i . asIndex . to \j -> adj ^?! vertexAt j
    do
      ifolding \adj ->
        adj
          ^.. imultiincidents' i
          . asIndex
          . to \(j, k) -> ((((i, j), k), j), adj ^?! vertexAt j)
  outDarts ::
    VertexIndex (Multigraph e v) ->
    IxFold
      (DartIndex (Multigraph e v))
      (Multigraph e v)
      (Dart (Multigraph e v))
  outDarts i = reindexed (\(j, k) -> ((i, j), k)) (imultiincidents' i)
  twinDartsOf ::
    DartIndex (Multigraph e v) ->
    Getter (Multigraph e v) [DartIndex (Multigraph e v)]
  twinDartsOf ((i, j), _) = to \(Multigraph (Adjacencies m)) -> do
    Adjacents _ es <- maybeToList (IntMap.lookup j m)
    is <- maybeToList (IntMap.lookup i es)
    flip morphism is $ Ix \k _ -> ((j, i), k)

instance Edges (Multigraph e v) where
  type EdgeIndex (Multigraph e v) = ((Int, Int), Natural)
  type Edge (Multigraph e v) = e
  edgeAt ::
    ((Int, Int), Natural) ->
    IxTraversal' ((Int, Int), Natural) (Multigraph e v) e
  edgeAt = dartAt

instance EdgeTraversal (Multigraph e v) (Multigraph e' v) where
  edges ::
    IxTraversal
      ((Int, Int), Natural)
      (Multigraph e v)
      (Multigraph e' v)
      e
      e'
  edges = darts

instance BidirGraph (Multigraph e v) where
  twin ::
    ((Int, Int), Natural) ->
    Getter (Multigraph e v) ((Int, Int), Natural)
  twin ((i, j), k) = to $ const ((j, i), k)
  positiveDart ::
    Multigraph e v -> ((Int, Int), Natural) -> ((Int, Int), Natural)
  positiveDart _ ((i, j), k)
    | i <= j = ((i, j), k)
    | otherwise = ((j, i), k)

instance Graph (Multigraph e v) where
  incidentEdges ::
    Int -> IxFold ((Int, Int), Natural) (Multigraph e v) e
  incidentEdges i = reindexed (\(j, k) -> ((i, j), k)) (imultiincidents' i)
  neighboursByEdge ::
    Int -> IxFold (((Int, Int), Natural), Int) (Multigraph e v) v
  neighboursByEdge = outNeighboursByDart

instance ConstructableGraph (Multigraph e v) where
  fromAdjacencies ::
    (Traversable t, Traversable h) =>
    t (Int, v, h (Int, e)) ->
    Multigraph e v
  fromAdjacencies =
    Multigraph
      . fromAdjacencies
      . morphism
        ( \(i, v, es) ->
            ( i
            , v
            , morphism (morphism @_ @_ @(->) @(->) pure) es
            )
        )
  ifromAdjacencies ::
    (IxTraversable Int t, IxTraversable Int h) =>
    t (v, h e) -> Multigraph e v
  ifromAdjacencies =
    Multigraph
      . ifromAdjacencies
      . morphism
        (morphism @_ @_ @(->) @(->) (morphism pure))

fromMultiAdjacencies ::
  (Traversable t, Traversable h) =>
  t (Int, v, h (Int, [e])) -> Multigraph e v
fromMultiAdjacencies = Multigraph . fromAdjacencies

ifromMultiAdjacencies ::
  (IxTraversable Int t, IxTraversable Int h) =>
  t (v, h [e]) -> Multigraph e v
ifromMultiAdjacencies = Multigraph . ifromAdjacencies

--

type IMultigraph :: Type -> Type -> Type -> Type
newtype IMultigraph i e v = IMultigraph {getIMultigraph :: IAdjacencies i [e] v}
  deriving (Eq, Ord, Show, Data.Functor, Data.Foldable, Data.Traversable)

instance Morphisms (->) (->) (IMultigraph i e) where
  morphism :: (v -> v') -> IMultigraph i e v -> IMultigraph i e v'
  morphism v_v' (IMultigraph adj) = IMultigraph (morphism v_v' adj)

instance Folds (->) (->) (IMultigraph i e) where
  foldWith :: (Monoid z) => (x -> z) -> IMultigraph i e x -> z
  foldWith v_z (IMultigraph adj) = foldWith v_z adj

instance Traversals (->) (->) (IMultigraph i e) where
  traverse ::
    (Applicative g) => (v -> g v') -> IMultigraph i e v -> g (IMultigraph i e v')
  traverse v_gv' (IMultigraph adj) = morphism IMultigraph do
    traverse v_gv' adj

instance Morphisms (Ix i) (->) (IMultigraph i e) where
  morphism :: Ix i v v' -> IMultigraph i e v -> IMultigraph i e v'
  morphism (Ix i_v_v') (IMultigraph adj) = IMultigraph (morphism (Ix i_v_v') adj)

instance Folds (Ix i) (->) (IMultigraph i e) where
  foldWith :: (Monoid z) => Ix i v z -> IMultigraph i e v -> z
  foldWith (Ix i_v_z) (IMultigraph adj) = foldWith (Ix i_v_z) adj

instance Traversals (Ix i) (->) (IMultigraph i e) where
  traverse ::
    (Applicative g) => Ix i v (g v') -> IMultigraph i e v -> g (IMultigraph i e v')
  traverse (Ix i_v_gv') (IMultigraph adj) = morphism IMultigraph do
    traverse (Ix i_v_gv') adj

instance Morphisms (->) (-->) (IMultigraph i) where
  morphism :: forall e e'. (e -> e') -> IMultigraph i e --> IMultigraph i e'
  morphism e_e' = Transform \(IMultigraph adj) ->
    IMultigraph
      ( transform
          ( morphism (morphism e_e' :: [e] -> [e']) ::
              Transform (->) (->) (IAdjacencies i [e]) (IAdjacencies i [e'])
          )
          adj
      )

instance Foldable2 (IMultigraph i) where
  foldWith2 :: (Monoid z) => (e -> z) -> (v -> z) -> IMultigraph i e v -> z
  foldWith2 e_z v_z (IMultigraph adj) = foldWith2 (foldWith e_z) v_z adj

instance Traversable2 (IMultigraph i) where
  traverse2 ::
    (Applicative g) =>
    (e -> g e') -> (v -> g v') -> IMultigraph i e v -> g (IMultigraph i e' v')
  traverse2 e_ge' v_gv' (IMultigraph adj) = morphism IMultigraph do
    traverse2 (traverse e_ge') v_gv' adj

instance (Ord i) => Vertices (IMultigraph i e v) where
  type VertexIndex (IMultigraph i e v) = i
  type Vertex (IMultigraph i e v) = v
  vertexAt :: i -> IxTraversal' i (IMultigraph i e v) v
  vertexAt i = iso getIMultigraph IMultigraph .> iadjacentsOf i <. icurrentL

instance (Ord i) => VertexTraversal (IMultigraph i e v) (IMultigraph i e v') where
  vertices :: IxTraversal i (IMultigraph i e v) (IMultigraph i e v') v v'
  vertices = conjoined traverse (traverse . Ix @i . ixed)

instance (Ord i) => Darts (IMultigraph i e v) where
  type DartIndex (IMultigraph i e v) = ((i, i), Natural)
  type Dart (IMultigraph i e v) = e
  dartAt ::
    ((i, i), Natural) -> IxTraversal' ((i, i), Natural) (IMultigraph i e v) e
  dartAt ((i, j), k) = iso getIMultigraph IMultigraph .> dartAt (i, j) <.> iindex k

instance (Ord i) => DartTraversal (IMultigraph i e v) (IMultigraph i e' v) where
  darts ::
    IxTraversal ((i, i), Natural) (IMultigraph i e v) (IMultigraph i e' v) e e'
  darts = iso getIMultigraph IMultigraph .> darts <.> traversed

multiIncidents' ::
  forall i e v. (Ord i) => i -> IxTraversal' i (IMultigraph i e v) [e]
multiIncidents' i =
  iso getIMultigraph IMultigraph . iadjacentsOf i . ioutgoingL . itraversed @i

imultiIncidents' ::
  forall i e v. (Ord i) => i -> IxTraversal' (i, Natural) (IMultigraph i e v) e
imultiIncidents' i =
  iso getIMultigraph IMultigraph
    .> iadjacentsOf i
    .> ioutgoingL
    .> itraversed @i
    <.> traversed

instance (Ord i) => Digraph (IMultigraph i e v) where
  points ::
    IMultigraph i e v ->
    DartIndex (IMultigraph i e v) ->
    ( VertexIndex (IMultigraph i e v)
    , VertexIndex (IMultigraph i e v)
    )
  points _ = fst
  dartsByPoints ::
    IMultigraph i e v ->
    VertexIndex (IMultigraph i e v) ->
    VertexIndex (IMultigraph i e v) ->
    [DartIndex (IMultigraph i e v)]
  dartsByPoints (IMultigraph (IAdjacencies adj)) i j = do
    IAdjacents _ es <- maybeToList (Map.lookup i adj)
    js <- maybeToList (Map.lookup j es)
    flip morphism js $ Ix \k _ -> ((i, j), k)
  outNeighboursByDart ::
    VertexIndex (IMultigraph i e v) ->
    IxFold
      (DartIndex (IMultigraph i e v), VertexIndex (IMultigraph i e v))
      (IMultigraph i e v)
      (Vertex (IMultigraph i e v))
  outNeighboursByDart i = conjoined
    do
      folding \adj ->
        adj ^.. multiIncidents' i . asIndex . to \j -> adj ^?! vertexAt j
    do
      ifolding \adj ->
        adj
          ^.. imultiIncidents' i
          . asIndex
          . to \(j, k) -> ((((i, j), k), j), adj ^?! vertexAt j)
  outDarts ::
    VertexIndex (IMultigraph i e v) ->
    IxFold
      (DartIndex (IMultigraph i e v))
      (IMultigraph i e v)
      (Dart (IMultigraph i e v))
  outDarts i = reindexed (\(j, k) -> ((i, j), k)) (imultiIncidents' i)
  twinDartsOf ::
    DartIndex (IMultigraph i e v) ->
    Getter (IMultigraph i e v) [DartIndex (IMultigraph i e v)]
  twinDartsOf ((i, j), _) = to \(IMultigraph (IAdjacencies m)) -> do
    IAdjacents _ es <- maybeToList (Map.lookup j m)
    is <- maybeToList (Map.lookup i es)
    flip morphism is $ Ix \k _ -> ((j, i), k)

instance (Ord i) => Edges (IMultigraph i e v) where
  type EdgeIndex (IMultigraph i e v) = ((i, i), Natural)
  type Edge (IMultigraph i e v) = e
  edgeAt ::
    ((i, i), Natural) -> IxTraversal' ((i, i), Natural) (IMultigraph i e v) e
  edgeAt = dartAt

instance (Ord i) => EdgeTraversal (IMultigraph i e v) (IMultigraph i e' v) where
  edges ::
    IxTraversal ((i, i), Natural) (IMultigraph i e v) (IMultigraph i e' v) e e'
  edges = darts

instance (Ord i) => BidirGraph (IMultigraph i e v) where
  twin :: ((i, i), Natural) -> Getter (IMultigraph i e v) ((i, i), Natural)
  twin ((i, j), k) = to $ const ((j, i), k)
  positiveDart :: IMultigraph i e v -> ((i, i), Natural) -> ((i, i), Natural)
  positiveDart _ ((i, j), k)
    | i <= j = ((i, j), k)
    | otherwise = ((j, i), k)

instance (Ord i) => Graph (IMultigraph i e v) where
  incidentEdges :: i -> IxFold ((i, i), Natural) (IMultigraph i e v) e
  incidentEdges i = reindexed (\(j, k) -> ((i, j), k)) (imultiIncidents' i)
  neighboursByEdge ::
    VertexIndex (IMultigraph i e v) ->
    IxFold
      (EdgeIndex (IMultigraph i e v), VertexIndex (IMultigraph i e v))
      (IMultigraph i e v)
      (Vertex (IMultigraph i e v))
  neighboursByEdge = outNeighboursByDart

instance (Ord i) => ConstructableGraph (IMultigraph i e v) where
  fromAdjacencies ::
    (Traversable t, Traversable h) =>
    t (i, v, h (i, e)) -> IMultigraph i e v
  fromAdjacencies =
    IMultigraph
      . fromAdjacencies
      . morphism \(i, v, es) ->
        (i, v, morphism (morphism @_ @_ @(->) @(->) pure) es)
  ifromAdjacencies ::
    (IxTraversable i t, IxTraversable i h) =>
    t (v, h e) -> IMultigraph i e v
  ifromAdjacencies =
    IMultigraph
      . ifromAdjacencies
      . morphism (morphism @_ @_ @(->) @(->) (morphism pure))

fromIMultiAdjacencies ::
  (Ord i, Traversable t, Traversable h) =>
  t (i, v, h (i, [e])) -> IMultigraph i e v
fromIMultiAdjacencies = IMultigraph . fromAdjacencies

ifromIMultiAdjacencies ::
  (Ord i, IxTraversable i t, IxTraversable i h) =>
  t (v, h [e]) -> IMultigraph i e v
ifromIMultiAdjacencies = IMultigraph . ifromAdjacencies
