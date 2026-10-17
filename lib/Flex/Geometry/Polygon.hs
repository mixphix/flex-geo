{-# LANGUAGE DefaultSignatures #-}
{-# OPTIONS_GHC -fplugin GHC.TypeLits.KnownNat.Solver #-}

module Flex.Geometry.Polygon
  ( Polygon
  , fromList
  , polygon
  , OuterBoundary (outerBoundary, outerBoundaryVertexAt, outerBoundaryEdges)
  , doubleSignedArea
  , centroid
  , convex
  , convexHull
  ) where

import Flex.Geometry.Components
import Flex.Geometry.Orientation
import Flex.Geometry.Point
import Flex.Graph
import Flex.Math
import Flex.Math.Category
import Flex.Math.Optics
import Flex.Math.Vector qualified as Vector

import Data.Bool
import Data.Enum (Enum (..))
import Data.Function (const, fix, flip)
import Data.List.NonEmpty (NonEmpty ((:|)))
import Data.List1 (data Sole, data (:||))
import Data.List1 qualified as List1
import Data.Maybe
import Data.Proxy (Proxy (..))
import Data.Type.Equality (type (~))
import Data.Type.Ord
import GHC.Err (error, undefined)
import GHC.TypeNats
import Text.Show (Show)

data Polygon x
  = forall n. (KnownNat n, 2 < n, 1 <= n, 1 + (n - 1) ~ n) => Polygon (V n (Point 2 x))
deriving instance (Show x) => Show (Polygon x)

fromList :: List1 (Point 2 x) -> Maybe (Polygon x)
fromList pts = withSomeSNat (length pts) \(SNat :: SNat n) ->
  case cmpNat (Proxy @1) (Proxy @n) of
    LTI -> case cmpNat (Proxy @2) (Proxy @n) of
      LTI -> case cmpNat (Proxy @(1 + (n - 1))) (Proxy @n) of
        EQI -> Just do (polygon .~ pts) (Polygon (undefined :: V n x))
        _ -> Nothing
      _ -> Nothing
    _ -> Nothing

polygon ::
  Lens (Polygon x) (Polygon y) (List1 (Point 2 x)) (List1 (Point 2 y))
polygon =
  lens
    (\(Polygon v) -> toList1Of components v)
    ( \(Polygon (_ :: V n x)) xs -> case Vector.fromList @n (List1.toList xs) of
        Nothing -> error "Flex.Geometry.Polygon.polygon: wrong length"
        Just v -> Polygon v
    )

instance (Ord x) => Eq (Polygon x) where
  (==) :: Polygon x -> Polygon x -> Bool
  Polygon (m :: V m (Point 2 x)) == Polygon (n :: V n (Point 2 x)) =
    case cmpNat (Proxy @m) (Proxy @n) of
      EQI -> case cmpNat (Proxy @((n - 1) + 1)) (Proxy @n) of
        EQI -> case cmpNat (Proxy @1) (Proxy @n) of
          LTI -> case cmpNat (Proxy @(1 + (n - 1))) (Proxy @n) of
            EQI -> Vector.shifted @(m - 1) m n || Vector.shifted @(m - 1) m (Vector.reverse n)
        _ -> False
      _ -> False

instance Morphisms (->) (->) Polygon where
  morphism :: (x -> y) -> Polygon x -> Polygon y
  morphism x_y (Polygon v) = Polygon (morphism (morphism @_ @_ @(->) @(->) x_y) v)
instance Folds (->) (->) Polygon where
  foldWith :: (Monoid z) => (x -> z) -> Polygon x -> z
  foldWith x_z (Polygon v) = foldWith (foldWith @_ @(->) x_z) v
instance Traversals (->) (->) Polygon where
  traverse :: (Applicative g) => (x -> g y) -> Polygon x -> g (Polygon y)
  traverse x_gy (Polygon v) = morphism Polygon (traverse (traverse @_ @(->) x_gy) v)
instance Folds1 (->) (->) Polygon where
  foldWith1 :: (Semigroup z) => (x -> z) -> Polygon x -> z
  foldWith1 x_z (Polygon v) = foldWith1 (foldWith1 @_ @(->) x_z) v
instance Traversals1 (->) (->) Polygon where
  traverse1 :: (Apply g) => (x -> g y) -> Polygon x -> g (Polygon y)
  traverse1 x_gy (Polygon v) = morphism Polygon (traverse1 (traverse1 @_ @(->) x_gy) v)

instance Morphisms (Ix Natural) (->) Polygon where
  morphism :: Ix Natural x y -> Polygon x -> Polygon y
  morphism (Ix i_x_y) (Polygon v) = Polygon (morphism (morphism @_ @_ @_ @(->) (Ix i_x_y)) v)
instance Folds (Ix Natural) (->) Polygon where
  foldWith :: (Monoid z) => Ix Natural x z -> Polygon x -> z
  foldWith (Ix i_x_z) (Polygon v) = foldWith (foldWith @_ @(->) (Ix i_x_z)) v
instance Traversals (Ix Natural) (->) Polygon where
  traverse :: (Applicative g) => Ix Natural x (g y) -> Polygon x -> g (Polygon y)
  traverse (Ix i_x_gy) (Polygon v) = morphism Polygon (traverse (traverse @_ @(->) (Ix i_x_gy)) v)
instance Folds1 (Ix Natural) (->) Polygon where
  foldWith1 :: (Semigroup z) => Ix Natural x z -> Polygon x -> z
  foldWith1 (Ix i_x_z) (Polygon v) = foldWith1 (foldWith1 @_ @(->) (Ix i_x_z)) v
instance Traversals1 (Ix Natural) (->) Polygon where
  traverse1 :: (Apply g) => Ix Natural x (g y) -> Polygon x -> g (Polygon y)
  traverse1 (Ix i_x_gy) (Polygon v) = morphism Polygon (traverse1 (traverse1 @_ @(->) (Ix i_x_gy)) v)

instance Indices (Polygon x) where
  type Index (Polygon x) = Natural
  type Value (Polygon x) = Point 2 x
  index :: Natural -> Traversal' (Polygon x) (Point 2 x)
  index i pxfx (Polygon (v :: V n (Point 2 x))) = morphism Polygon (index i pxfx v)

instance Vertices (Polygon x) where
  type VertexIndex (Polygon x) = Natural
  type Vertex (Polygon x) = Point 2 x
  vertexAt :: Natural -> IxTraversal' Natural (Polygon x) (Point 2 x)
  vertexAt n = polygon . iindex n

instance VertexTraversal (Polygon x) (Polygon y) where
  vertices :: IxTraversal Natural (Polygon x) (Polygon y) (Point 2 x) (Point 2 y)
  vertices = conjoined (polygon . traversed) (polygon . traversed)

instance Darts (Polygon x) where
  type DartIndex (Polygon x) = (Natural, Natural)
  type Dart (Polygon x) = ()
  dartAt :: (Natural, Natural) -> IxTraversal' (Natural, Natural) (Polygon x) ()
  dartAt (i, j) pufu poly = morphism (const poly) (ixed pufu (i, j) ())

instance DartTraversal (Polygon x) (Polygon x) where
  darts :: IxTraversal' (Natural, Natural) (Polygon x) ()
  darts = conjoined
    do
      \u_fu poly ->
        morphism
          (const poly)
          ( vertices @(Polygon x) @(Polygon x)
              ( \x ->
                  morphism
                    (const x)
                    (u_fu () *> u_fu ())
              )
              poly
          )
    do
      \pufu poly ->
        morphism
          (const poly)
          ( vertices @(Polygon x) @(Polygon x)
              ( Ix \i x ->
                  morphism
                    (const x)
                    (ixed pufu (i, succ i) () *> ixed pufu (succ i, i) ())
              )
              poly
          )

instance Edges (Polygon x) where
  type EdgeIndex (Polygon x) = Natural
  type Edge (Polygon x) = ()
  edgeAt :: Natural -> IxTraversal' Natural (Polygon x) ()
  edgeAt i pufu poly = morphism (const poly) (ixed pufu i ())

instance EdgeTraversal (Polygon x) (Polygon x) where
  edges :: IxTraversal' Natural (Polygon x) ()
  edges = conjoined
    do
      \u_fu poly ->
        morphism
          (const poly)
          ( vertices @(Polygon x) @(Polygon x)
              (\x -> morphism (const x) (u_fu ()))
              poly
          )
    do
      \pufu poly ->
        morphism
          (const poly)
          ( vertices @(Polygon x) @(Polygon x)
              (Ix \i x -> morphism (const x) (ixed pufu i ()))
              poly
          )

instance Digraph (Polygon x) where
  points ::
    Polygon x ->
    (Natural, Natural) ->
    (Natural, Natural)
  points _ = id
  dartsByPoints :: Polygon x -> Natural -> Natural -> [(Natural, Natural)]
  dartsByPoints gr i j
    | j == succ i || (i == lengthOf vertices gr && j == zero) = [(i, j)]
    | otherwise = []
  outDarts :: Natural -> IxFold (Natural, Natural) (Polygon x) ()
  outDarts i = conjoined
    do \u_fu gr -> morphism (const gr) (u_fu () *> u_fu ())
    do
      \pufu gr ->
        morphism
          (const gr)
          (ixed pufu (i, succ i) () *> ixed pufu (succ i, i) ())
  twinDartsOf ::
    (Natural, Natural) -> Getter (Polygon x) [(Natural, Natural)]
  twinDartsOf (i, j) = to (const [(j, i)])

instance BidirGraph (Polygon x) where
  twin :: (Natural, Natural) -> Getter (Polygon x) ((Natural, Natural))
  twin (i, j) = to (const (j, i))
  positiveDart :: Polygon x -> Natural -> (Natural, Natural)
  positiveDart _ i = (i, succ i)

class (VertexTraversal gr gr) => OuterBoundary gr where
  outerBoundary :: IxTraversal1' (VertexIndex gr) gr (Vertex gr)
  outerBoundaryVertexAt ::
    VertexIndex gr -> IxGetter (VertexIndex gr) gr (Vertex gr)
  outerBoundaryEdges ::
    IxFold1 (VertexIndex gr, VertexIndex gr) gr (Vertex gr, Vertex gr)
  default outerBoundaryEdges ::
    (VertexIndex gr ~ Natural) =>
    IxFold1 (VertexIndex gr, VertexIndex gr) gr (Vertex gr, Vertex gr)
  outerBoundaryEdges = ifolding1 \gr ->
    let n = lengthOf vertices gr
        succ' x = succ x `remainder` n
     in flip morphism (itoList1Of outerBoundary gr) \(i, u) ->
          let (j, v) = gr ^@. outerBoundaryVertexAt (succ' i)
           in ((i, j), (u, v))

outerBoundaryWithNeighbours ::
  (OuterBoundary gr, VertexIndex gr ~ Natural) =>
  IxFold1
    (VertexIndex gr, (VertexIndex gr, VertexIndex gr))
    gr
    (Vertex gr, (Vertex gr, Vertex gr))
outerBoundaryWithNeighbours = ifolding1 \gr ->
  let n = lengthOf vertices gr
   in flip morphism (itoList1Of outerBoundary gr) \(i, u) ->
        let (j, v) = gr ^@. outerBoundaryVertexAt ((i + n - one) `remainder` n)
            (k, w) = gr ^@. outerBoundaryVertexAt ((i + n + one) `remainder` n)
         in ((i, (j, k)), (u, (v, w)))

instance OuterBoundary (Polygon x) where
  outerBoundary :: IxTraversal1' Natural (Polygon x) (Point 2 x)
  outerBoundary = conjoined (polygon . traversed1) (polygon . traversed1)
  outerBoundaryVertexAt :: Natural -> IxGetter Natural (Polygon x) (Point 2 x)
  outerBoundaryVertexAt i pxfx (Polygon v) =
    morphism (Polygon . flip (Vector.setV i) v) (ixed pxfx i (v ! i))

doubleSignedArea ::
  (AdditiveAbelian x, Subtraction x x x, Multiplication x x x) =>
  Polygon x -> x
doubleSignedArea poly =
  sum [p.x * q.y - q.x * p.y | (p, q) <- poly ^.. outerBoundaryEdges]

centroid ::
  forall x.
  (AdditiveAbelian x, Subtraction x x x, Multiplicative x, Division x x x) =>
  Polygon x -> Point 2 x
centroid poly = Point do
  sum
    [ (p.v + q.v) *. (p.x * q.y - q.x * p.y) :: V 2 x
    | (p, q) <- poly ^.. outerBoundaryEdges
    ]
    /. (three * doubleSignedArea poly)
 where
  three = one + one + one

convex ::
  (Ord x, Subtraction x x x, Multiplication x x x) => Polygon x -> Bool
convex poly =
  allOf
    outerBoundaryWithNeighbours
    (\(v, (u, w)) -> orientation u v w /= Clockwise)
    poly
    || allOf
      outerBoundaryWithNeighbours
      (\(v, (u, w)) -> orientation u v w /= Counterclockwise)
      poly

convexHull ::
  forall x.
  (Ord x, Show x, Subtraction x x x, Multiplication x x x) =>
  Polygon x -> Polygon x
convexHull poly =
  let uxdy :: List1 (Point 2 x)
      uxdy =
        List1.sortBy
          (\(Point (V2 x0 y0)) (Point (V2 x1 y1)) -> compare x0 x1 <> compare y1 y0)
          (poly ^. polygon)

      cleanMiddle :: List1 (Point 2 x) -> List1 (Point 2 x)
      cleanMiddle h@(_ :| [_]) = h
      cleanMiddle h@(z :|| y :|| x :| rest) = case orientation x y z of
        Clockwise -> h
        _ -> cleanMiddle (z :|| x :| rest)
      cleanMiddle _ = error "Flex.Geometry.Polygon.cleanMiddle: too few points"

      hull'' :: List1 (Point 2 x) -> [Point 2 x] -> List1 (Point 2 x)
      hull'' = fix \rec h -> \case
        [] -> h
        p : ps -> rec (cleanMiddle (p :|| h)) ps

      hull' :: List1 (Point 2 x) -> List1 (Point 2 x)
      hull' (a :|| b :| pts) = hull'' (b :|| Sole a) pts
      hull' _ = error "Flex.Geometry.Polygon.hull': too few points"

      _ :| upper = hull' uxdy
      _ :| lower = hull' (List1.reverse uxdy)
   in fromMaybe
        (error "Flex.Geometry.Polygon.convexHull: too few points")
        (fromList =<< List1.list1 (lower <> upper))
