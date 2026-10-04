{-# LANGUAGE RecordWildCards #-}

module Flex.Geometry.Intersection.Segments where

import Flex.Geometry.Intersection
import Flex.Geometry.Line
import Flex.Geometry.Orientation
import Flex.Geometry.Point
import Flex.Math
import Flex.Math.Category
import Flex.Math.Function
import Flex.Math.Matrix
import Flex.Math.Module (quadrature)
import Flex.Math.Optics

import Data.Bool
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Maybe
import Data.Semigroup (First (..))
import Data.Set (Set)
import Data.Set qualified as Set
import GHC.Err (undefined)
import GHC.Records (HasField (..))
import Text.Show (Show)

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

data Crossing
  = Starting
  | TrueCross
  | Ending
  deriving (Eq, Ord, Show)

location ::
  (Ord x, Field x, Conjugate x) => Point 2 x -> Segment 2 x -> Maybe Crossing
location p seg = do
  guard (pointUpon p seg)
  pure
    if
      | p == seg.start -> Starting
      | p == seg.end -> Ending
      | otherwise -> TrueCross

data AtCross x = AtCross
  { starts :: Set (ByStart x)
  , insides :: Set (Segment 2 x)
  , ends :: Set (ByEnd x)
  }
  deriving (Eq, Show)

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
crosspointAll p segs = Crosspoint p case filter (pointUpon p) segs of
  [] -> mempty
  xs -> do
    let crossings =
          Map.fromList
            [ (l, Set.singleton s)
            | s <- xs
            , l <- maybeToList (location p s)
            ]
    AtCross
      (morphism (OrdArrow ByStart) (Map.findWithDefault mempty Starting crossings))
      (Map.findWithDefault mempty TrueCross crossings)
      (morphism (OrdArrow ByEnd) (Map.findWithDefault mempty Ending crossings))

crosspoint ::
  (Ord x, Field x, Conjugate x, Signed x) =>
  Segment 2 x -> Segment 2 x -> Maybe (Crosspoint x)
crosspoint seg0 seg1 =
  intersection seg0 seg1 >>= \case
    SegmentSegmentSegmentIntersection _ -> nil
    SegmentSegmentPointIntersection p -> (pure . Crosspoint p) do
      let crossings =
            Map.fromList
              [ (l, Set.singleton s)
              | s <- [seg0, seg1]
              , l <- maybeToList (location p s)
              ]
      AtCross
        (morphism (OrdArrow ByStart) (Map.findWithDefault mempty Starting crossings))
        (Map.findWithDefault mempty TrueCross crossings)
        (morphism (OrdArrow ByEnd) (Map.findWithDefault mempty Ending crossings))
