{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecordWildCards #-}

module Flex.Geometry.Intersection.Segments
  ( ByStart (ByStart, segment)
  , ByEnd (ByEnd, segment)
  , AtCross (starts, insides, ends)
  , segmentsAtCross
  , intersections
  , splitOn
  ) where

import Flex.Geometry.Intersection
import Flex.Geometry.Line
import Flex.Geometry.Orientation
import Flex.Geometry.Point
import Flex.Math
import Flex.Math.Category
import Flex.Math.Function
import Flex.Math.Module (quadrature)
import Flex.Math.Optics

import Data.Bool
import Data.List qualified as List
import Data.List1 (data Sole)
import Data.List1 qualified as List1
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe
import Data.Ord
import Data.Semigroup (First (..))
import Data.Set (Set)
import Data.Set qualified as Set
import Debug.Trace qualified as Debug
import Flex.Math.Category qualified as Flex
import GHC.Err (error)
import GHC.Records (HasField (..))
import Text.Show (Show (..))

newtype ByStart x = ByStart {segment :: Segment 2 x}
  deriving (Show)
instance (Ord x) => Eq (ByStart x) where
  (==) :: ByStart x -> ByStart x -> Bool
  ByStart seg0 == ByStart seg1 = seg0.start == seg1.start
instance (Ord x, AdditiveGroup x, Multiplicative x) => Ord (ByStart x) where
  compare :: ByStart x -> ByStart x -> Ordering
  ByStart seg0 `compare` ByStart seg1 =
    compare seg0.start seg1.start
      <> around
        seg0.start
        seg0.end
        seg1.end

newtype ByEnd x = ByEnd {segment :: Segment 2 x}
  deriving (Show)
instance (Ord x) => Eq (ByEnd x) where
  (==) :: ByEnd x -> ByEnd x -> Bool
  ByEnd seg0 == ByEnd seg1 = seg0.end == seg1.end
instance (Ord x, AdditiveGroup x, Multiplicative x) => Ord (ByEnd x) where
  compare :: ByEnd x -> ByEnd x -> Ordering
  ByEnd seg0 `compare` ByEnd seg1 =
    compare seg0.end seg1.end
      <> around
        seg0.end
        seg0.start
        seg1.start

data AtCross x = AtCross
  { starts :: Set (ByStart x)
  , insides :: Set (Segment 2 x)
  , ends :: Set (ByEnd x)
  }
  deriving (Eq, Show)

segmentsAtCross :: Fold (AtCross x) (Segment 2 x)
segmentsAtCross seg_fseg x =
  (to (.starts) . foldring foldr . to (.segment)) seg_fseg x
    *> (to (.insides) . foldring foldr) seg_fseg x
    *> (to (.ends) . foldring foldr . to (.segment)) seg_fseg x

mergeInteriors ::
  forall x.
  (Ord x, Field x, Conjugate x, Signed x) =>
  Maybe (Point 2 x) -> Set (Segment 2 x) -> Set (Segment 2 x) -> Set (Segment 2 x)
mergeInteriors = \case
  Just p -> mergeInteriorsAt p
  Nothing -> \i0 i1 -> case Set.minView i0 of
    Nothing -> i1
    Just (i0i, i0') -> case Set.minView i1 of
      Nothing -> i0
      Just (i1i, i1') -> case intersection i0i i1i of
        Nothing -> mergeInteriors Nothing i0' i1'
        Just (SegmentSegmentPointIntersection p) -> mergeInteriorsAt p i0 i1
        Just (SegmentSegmentSegmentIntersection seg) ->
          let noncolinear s = case (orientation seg.start seg.end s.start, orientation seg.start seg.end s.end) of
                (Colinear, Colinear) -> False
                _ -> True
              angled = filter noncolinear (Set.toAscList i0' <> Set.toAscList i1')
           in case justs (intersection seg) angled of
                SegmentSegmentPointIntersection interior : _ -> mergeInteriorsAt interior i0' i1'
                _ -> Set.singleton seg

mergeInteriorsAt ::
  forall x.
  (Ord x, Ring x, Conjugate x) =>
  Point 2 x -> Set (Segment 2 x) -> Set (Segment 2 x) -> Set (Segment 2 x)
mergeInteriorsAt p i0 i1 = Set.fromAscList do
  mergeSortedBy (compareInteriors p) (Set.toAscList i0) (Set.toAscList i1)

compareInteriors ::
  forall x.
  (Ord x, Ring x, Conjugate x) =>
  Point 2 x -> Segment 2 x -> Segment 2 x -> Ordering
compareInteriors p seg0 seg1 =
  around p seg0.start seg1.start
    <> comparing (quadrature p.v) seg0.start.v seg1.start.v
    <> comparing (quadrature p.v) seg0.end.v seg1.end.v

instance (Ord x, Field x, Conjugate x, Signed x) => Semigroup (AtCross x) where
  (<>) :: AtCross x -> AtCross x -> AtCross x
  AtCross s0 i0 e0 <> AtCross s1 i1 e1 =
    let starts = s0 <> s1
        ends = e0 <> e1
        _x =
          foldWith (\s -> Just (First s.segment.start)) starts
            <|> foldWith (\e -> Just (First e.segment.end)) ends
        insides = mergeInteriors (morphism getFirst _x) i0 i1
     in AtCross{..}
instance (Ord x, Field x, Conjugate x, Signed x) => Monoid (AtCross x) where
  mempty :: AtCross x
  mempty = AtCross Set.empty Set.empty Set.empty

data Crosspoint x = Crosspoint
  { point :: Point 2 x
  , atCross :: AtCross x
  }
  deriving (Eq, Show)

crosspointAll ::
  (Ord x, Field x, Conjugate x, Signed x) =>
  Point 2 x -> [Segment 2 x] -> Crosspoint x
crosspointAll p segs = Crosspoint p case justs (\seg -> morphism (,seg) (pointUpon p seg)) segs of
  [] -> mempty
  xs -> do
    let crossings =
          Map.fromListWith
            (<>)
            [ (l, Set.singleton s)
            | (l, s) <- xs
            ]
    AtCross
      (morphism (OrdArrow ByStart) (Map.findWithDefault mempty AtStart crossings))
      (Map.findWithDefault mempty Interior crossings)
      (morphism (OrdArrow ByEnd) (Map.findWithDefault mempty AtEnd crossings))

crosspoint ::
  (Ord x, Field x, Conjugate x, Signed x) =>
  Segment 2 x -> Segment 2 x -> Maybe (Crosspoint x)
crosspoint seg0 seg1 =
  intersection seg0 seg1 >>= \case
    SegmentSegmentSegmentIntersection _ -> nil
    SegmentSegmentPointIntersection p -> (pure . Crosspoint p) do
      let crossings =
            Map.fromListWith
              (<>)
              [ (l, Set.singleton s)
              | s <- [seg0, seg1]
              , l <- maybeToList (pointUpon p s)
              ]
      AtCross
        (morphism (OrdArrow ByStart) (Map.findWithDefault mempty AtStart crossings))
        (Map.findWithDefault mempty Interior crossings)
        (morphism (OrdArrow ByEnd) (Map.findWithDefault mempty AtEnd crossings))

data Event x
  = Starts (Point 2 x) (List1 (Segment 2 x))
  | Crosses (Point 2 x) (Segment 2 x) (Segment 2 x)
  | Ends (Point 2 x) (Segment 2 x)
  deriving (Eq, Show)

instance (Ord x) => Ord (Event x) where
  compare :: Event x -> Event x -> Ordering
  compare =
    comparing (.point) <> \cases
      (Starts _ _) (Starts _ _) -> EQ
      (Starts _ _) _ -> LT
      (Crosses _ _ _) (Starts _ _) -> GT
      (Crosses _ _ _) (Crosses _ _ _) -> EQ
      (Crosses _ _ _) (Ends _ _) -> LT
      (Ends _ _) (Ends _ _) -> EQ
      (Ends _ _) _ -> GT

instance HasField "point" (Event x) (Point 2 x) where
  getField :: Event x -> Point 2 x
  getField = \case
    Starts p _ -> p
    Crosses p _ _ -> p
    Ends p _ -> p

initialize :: (Ord x) => Segment 2 x -> [Event x]
initialize seg =
  [ Starts seg.least (Sole seg)
  , Ends seg.greatest seg
  ]

groupStarts :: (Ord x) => [Event x] -> [Event x]
groupStarts = \case
  [] -> nil
  Starts p segs : es -> do
    let (segs'List, rest) = List.span ((p ==) . (.point)) es
        segs' =
          foldWith
            \case
              Starts _ ss -> List1.toList ss
              _ -> []
            segs'List
    Starts p (segs List1.<| segs') : (groupStarts rest)
  e : es -> e : groupStarts es

splitOn :: (x ~> y) -> y -> [x] -> ([x], [x], [x])
splitOn (OrdArrow x_y) y xs =
  let with o y' = compare y' y == o
      (l, xs') = List.span (with LT . x_y) xs
      (m, r) = List.span (with EQ . x_y) xs'
   in (l, m, r)

sweep ::
  (Ord x, Field x, Conjugate x, Signed x, Show x) =>
  Set (Event x) -> [Segment 2 x] -> [Crosspoint x]
sweep queue structure = case Set.minView queue of
  Nothing -> nil
  Just (event, queue') -> handle event queue' structure

containing ::
  (Ord x, Field x, Conjugate x, Signed x) =>
  Point 2 x ->
  [Segment 2 x] ->
  ([Segment 2 x], [Segment 2 x], [Segment 2 x])
containing p structure =
  let (b, m0, a0) =
        splitOn
          (OrdArrow \seg -> seg.line.yx p.y)
          (pure p.x)
          structure
      (m1, a1) = List.span ((Just Interior ==) . pointUpon p) a0
   in (b, m0 <> m1, a1)

toStructure ::
  (Ord x, Field x, Conjugate x, Signed x) =>
  Point 2 x ->
  [Segment 2 x] ->
  [Segment 2 x]
toStructure p segs =
  let (hs', xs') = List.partition (\seg -> seg.start.y == seg.end.y) segs
      hs = List.sort hs'
      _Y =
        List1.withList1
          (error "toStructure: no maximum y coordinate")
          List1.maximum
          [ q.y
          | s <- segs
          , q <- [s.start, s.end]
          , q.y < p.y
          ]
      xs = List.sortBy (comparing (\seg -> seg.line.yx _Y)) xs'
   in mergeSorted hs xs

nextEvent ::
  (Field x, Conjugate x, Signed x) =>
  Point 2 x -> Segment 2 x -> Segment 2 x -> Maybe (Event x)
nextEvent p seg0 seg1 =
  intersection seg0 seg1 >>= \case
    SegmentSegmentPointIntersection q ->
      guard (p < q) >> guard (seg0 /= seg1) >> pure (Crosses q seg0 seg1)
    _ -> nil

app :: (x -> y -> Maybe z) -> [x] -> [y] -> [z]
app x_y_mz mx my = Flex.do
  x <- mx
  y <- my
  maybeToList (x_y_mz x y)

handle ::
  forall x.
  (Ord x, Field x, Conjugate x, Signed x, Show x) =>
  Event x -> Set (Event x) -> [Segment 2 x] -> [Crosspoint x]
handle event queue structure =
  let p = event.point
      starts = case event of
        Starts _ segs -> List1.toList segs
        Crosses _ s0 s1 -> Set.toAscList (Set.fromList [s0, s1])
        _ -> []
      (before, contains'', after) = containing p structure
      (ends, contains') = List.partition ((p ==) . (.end)) contains''
      contains = filter ((p /=) . (.start)) contains'
      new = toStructure p (starts <> contains')
      xp = case  Set.toList (Set.fromList (starts <> contains <> ends)) of
        [s0, s1] -> crosspoint s0 s1
        xs@(_ : _ : _) -> pure (crosspointAll p xs)
        _ -> nil
      msegL = List.sortOn (Down . (.greatest)) before
      msegR = List.sortOn (.least) after
      events = case List1.list1 new of
        Nothing -> app (nextEvent p) msegL msegR
        Just new1 -> do
          let s0 = List1.minimum new1
              s1 = List1.maximum new1
           in fold
                [ app (nextEvent p) msegL (pure s0)
                , app (nextEvent p) (pure s1) msegR
                ]
      queue' = foldr Set.insert queue events
      structure' = mergeSorted (mergeSorted before new) after
      traceString =
        List.unlines
          [ "event: " <> show event
          , "queue: " <> show queue
          , "structure: " <> show structure
          , "new: " <> show new
          , "before: " <> show before
          , "starts: " <> show starts
          , "contains: " <> show contains
          , "ends: " <> show ends
          , "after: " <> show after
          , "xp: " <> show xp
          , "msegL: " <> show msegL
          , "msegR: " <> show msegR
          , "events: " <> show events
          ]
   in Debug.trace traceString do maybe id (:) xp (sweep queue' structure')

mergeCrosspoints ::
  (Ord x, Field x, Conjugate x, Signed x) =>
  [Crosspoint x] -> Map (Point 2 x) (AtCross x)
mergeCrosspoints =
  foldr (Map.unionWith (<>)) Map.empty . morphism \xp ->
    Map.singleton xp.point xp.atCross

intersections ::
  (Foldable f, Field x, Conjugate x, Signed x, Show x) =>
  f (Segment 2 x) -> Map (Point 2 x) (AtCross x)
intersections segs =
  let events = Set.fromList (groupStarts (List.sort (foldWith initialize segs)))
   in mergeCrosspoints (sweep events [])
