{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-duplicate-exports #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Flex.Geometry.Intersection
  ( PointUpon (Upon, pointUpon)
  , UponSegment (..)
  , UponHalfSpace (..)
  , Intersection (Intersect, intersection)
  , Intersect (..)
  , lineYX
  , lineXY
  ) where

import Flex.Geometry.HalfSpace
import Flex.Geometry.Hyperplane
import Flex.Geometry.Line
import Flex.Geometry.Plane
import Flex.Geometry.Point
import Flex.Geometry.Polygon
import Flex.Geometry.Sphere
import Flex.Math
import Flex.Math.Category qualified as Flex
import Flex.Math.LieBracket
import Flex.Math.Matrix
import Flex.Math.Optics

import Data.Bool
import Data.Either
import Data.Interval
  ( intersect
  , within
  , data (:--:)
  )
import Data.Kind
import Data.List qualified as List
import Data.Maybe
import Data.Set qualified as Set
import Data.Tuple
import Data.Type.Equality (type (~))
import Data.Type.Ord
import GHC.Err (error)
import GHC.Records
import GHC.TypeNats
import Text.Show (Show)

class PointUpon geo n x where
  type Upon geo :: Type
  type Upon geo = Bool
  pointUpon :: Point n x -> geo -> Upon geo

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  PointUpon (Line n x) n x
  where
  pointUpon :: Point n x -> Line n x -> Bool
  pointUpon a line =
    a == line.through
      || zero `List.elem` orthogonalize [line.through -. a, line.v]

instance
  (KnownNat n, Eq x, Field x, Conjugate x, Signed x) =>
  PointUpon (Ray n x) n x
  where
  pointUpon :: Point n x -> Ray n x -> Bool
  pointUpon a ray =
    a == ray.line.through || Flex.do
      pointUpon a ray.line
        && toward (a -. ray.line.through) ray.line.v == Just Toward

data UponSegment
  = AtStart
  | Interior
  | AtEnd
  deriving (Eq, Ord, Show)

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  PointUpon (Segment n x) n x
  where
  type Upon (Segment n x) = Maybe UponSegment
  pointUpon :: Point n x -> Segment n x -> Maybe UponSegment
  pointUpon p seg = Flex.do
    guard (pointUpon p seg.line && Meridian p `within` seg.interval)
    if
      | p == seg.start -> pure AtStart
      | p == seg.end -> pure AtEnd
      | otherwise -> pure Interior

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  PointUpon (Plane n x) n x
  where
  pointUpon :: Point n x -> Plane n x -> Bool
  pointUpon a plane =
    let Point ta = plane.through - a
        [w0, w1] = orthogonalize [plane.direction0, plane.direction1]
     in quadrance ta == zero
          || ta == projection w0 ta + projection w1 ta

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  PointUpon (Sphere n x) n x
  where
  pointUpon :: Point n x -> Sphere n x -> Bool
  pointUpon p sphere =
    2 √ (p.v <•> sphere.centre.v).unScalar == sphere.radius

instance
  (KnownNat n, Ord x, Root x, Conjugate x) =>
  PointUpon (Ball n x) n x
  where
  pointUpon :: Point n x -> Ball n x -> Bool
  pointUpon p (Ball sphere) =
    2 √ (p.v <•> sphere.centre.v).unScalar <= sphere.radius

instance
  (KnownNat n, Eq x, Ring x, Conjugate x) =>
  PointUpon (Hyperplane n x) n x
  where
  pointUpon :: Point n x -> Hyperplane n x -> Bool
  pointUpon p hy = hy.at p == zero

data UponHalfSpace
  = Outside
  | Boundary
  | Inside
  deriving (Eq, Ord, Show)

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  PointUpon (HalfSpace n x) n x
  where
  type Upon (HalfSpace n x) = UponHalfSpace
  pointUpon :: Point n x -> HalfSpace n x -> UponHalfSpace
  pointUpon p hs =
    let side = compare zero (hs.hyperplane.at p)
     in case hs.direction of
          Toward -> case side of
            LT -> Outside
            EQ -> Boundary
            GT -> Inside
          Away -> case side of
            LT -> Inside
            EQ -> Boundary
            GT -> Outside

--

class Intersection geo geo' where
  data Intersect geo geo' :: Type
  intersection :: geo -> geo' -> Maybe (Intersect geo geo')

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Point n x) (Line n x)
  where
  newtype Intersect (Point n x) (Line n x)
    = PointLineIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Line n x -> Maybe (Intersect (Point n x) (Line n x))
  intersection p line =
    guard (pointUpon p line) >> pure (PointLineIntersection p)

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Line n x) (Point n x)
  where
  newtype Intersect (Line n x) (Point n x)
    = LinePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Point n x -> Maybe (Intersect (Line n x) (Point n x))
  intersection line p =
    guard (pointUpon p line) >> pure (LinePointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x) =>
  Intersection (Point n x) (Ray n x)
  where
  newtype Intersect (Point n x) (Ray n x)
    = PointRayIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Ray n x -> Maybe (Intersect (Point n x) (Ray n x))
  intersection p q =
    guard (pointUpon p q) >> pure (PointRayIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  Intersection (Point n x) (Segment n x)
  where
  newtype Intersect (Point n x) (Segment n x)
    = PointSegmentIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Segment n x -> Maybe (Intersect (Point n x) (Segment n x))
  intersection p seg = do
    _ <- pointUpon p seg
    pure (PointSegmentIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  Intersection (Segment n x) (Point n x)
  where
  newtype Intersect (Segment n x) (Point n x)
    = SegmentPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Point n x -> Maybe (Intersect (Segment n x) (Point n x))
  intersection seg p = do
    _ <- pointUpon p seg
    pure (SegmentPointIntersection p)

instance
  (KnownNat n, Eq x, Field x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Line n x)
  where
  data Intersect (Line n x) (Line n x)
    = LineLinePointIntersection (Point n x)
    | LineLineLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Line n x -> Maybe (Intersect (Line n x) (Line n x))
  intersection line0 line1
    | parallel line0 line1 = Flex.do
        guard (pointUpon line0.through line1 && pointUpon line1.through line0)
        pure (LineLineLineIntersection line0)
    | otherwise = Flex.do
        sys <- uncolumns @n @2 [line0.v, negative line1.v]
        let rs = rows sys
            xs = orthogonalize rs
        case List.filter
          ((zero /=) . quadrance . snd)
          (List.zip [0 ..] xs) of
          [] -> nil
          [_] -> pure (LineLineLineIntersection line0)
          (i, _) : (j, _) : _ -> Flex.do
            r <- unrows @2 @2 [rs List.!! i, rs List.!! j]
            guard (determinant r /= zero)
            let s =
                  negative
                    ( V2
                        (line0.through.v ! from i - line1.through.v ! from i)
                        (line0.through.v ! from j - line1.through.v ! from j)
                    )
                x = system r s
            pure (LineLinePointIntersection (lineAt line0 (x ! 0)))

lineYX :: (Eq x, Field x, Conjugate x, Signed x) => Line 2 x -> x -> Maybe x
lineYX line y =
  (intersection line =<< linePointVector (Point (V2 zero y)) (V2 one zero))
    >>= \case
      LineLinePointIntersection p -> pure p.x
      LineLineLineIntersection _ -> nil

lineXY :: (Eq x, Field x, Conjugate x, Signed x) => Line 2 x -> x -> Maybe x
lineXY line x =
  (intersection line =<< linePointVector (Point (V2 x zero)) (V2 zero one))
    >>= \case
      LineLinePointIntersection p -> pure p.y
      LineLineLineIntersection _ -> nil

instance
  (Eq x, Field x, Conjugate x, Signed x) =>
  HasField "yx" (Line 2 x) (x -> Maybe x)
  where
  getField :: Line 2 x -> x -> Maybe x
  getField = lineYX

instance
  (Eq x, Field x, Conjugate x, Signed x) =>
  HasField "xy" (Line 2 x) (x -> Maybe x)
  where
  getField :: Line 2 x -> x -> Maybe x
  getField = lineXY

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray n x) (Line n x)
  where
  data Intersect (Ray n x) (Line n x)
    = RayLinePointIntersection (Point n x)
    | RayLineRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x -> Line n x -> Maybe (Intersect (Ray n x) (Line n x))
  intersection ray line =
    intersection ray.line line >>= \case
      LineLineLineIntersection _ -> pure (RayLineRayIntersection ray)
      LineLinePointIntersection p ->
        guard (pointUpon p ray) >> pure (RayLinePointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Line n x)
  where
  data Intersect (Segment n x) (Line n x)
    = SegmentLinePointIntersection (Point n x)
    | SegmentLineSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Line n x -> Maybe (Intersect (Segment n x) (Line n x))
  intersection seg line =
    intersection seg.line line >>= \case
      LineLineLineIntersection _ -> pure (SegmentLineSegmentIntersection seg)
      LineLinePointIntersection p ->
        pointUpon p seg >> pure (SegmentLinePointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Line n x) (Ray n x)
  where
  data Intersect (Line n x) (Ray n x)
    = LineRayPointIntersection (Point n x)
    | LineRayRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Ray n x -> Maybe (Intersect (Line n x) (Ray n x))
  intersection line ray =
    intersection line ray.line >>= \case
      LineLineLineIntersection _ -> pure (LineRayRayIntersection ray)
      LineLinePointIntersection p -> do
        guard (pointUpon p ray) >> pure (LineRayPointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Segment n x)
  where
  data Intersect (Line n x) (Segment n x)
    = LineSegmentPointIntersection (Point n x)
    | LineSegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Segment n x -> Maybe (Intersect (Line n x) (Segment n x))
  intersection line seg =
    intersection line seg.line >>= \case
      LineLineLineIntersection _ -> pure (LineSegmentSegmentIntersection seg)
      LineLinePointIntersection p ->
        pointUpon p seg >> pure (LineSegmentPointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray n x) (Ray n x)
  where
  data Intersect (Ray n x) (Ray n x)
    = RayRayPointIntersection (Point n x)
    | RayRaySegmentIntersection (Segment n x)
    | RayRayRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x -> Ray n x -> Maybe (Intersect (Ray n x) (Ray n x))
  intersection ray0 ray1 =
    intersection ray0.line ray1.line >>= \case
      LineLineLineIntersection line
        | pointUpon line.through ray0 && pointUpon line.through ray1
        , Just dir <- toward ray0.line.v ray1.line.v -> pure case dir of
            Toward -> RayRayRayIntersection ray0
            Away ->
              let o = (largestInDirection ray1.line.v)
                    Flex.do ray0.line.through
                    Flex.do ray1.line.through
                  i = (largestInDirection ray0.line.v)
                    Flex.do ray0.line.through
                    Flex.do ray1.line.through
               in case segment Toward o i of
                    Nothing -> RayRayPointIntersection ray0.line.through
                    Just seg -> RayRaySegmentIntersection seg
        | pointUpon line.through ray0 -> Flex.do
            _ <- toward line.v ray1.line.v
            ray <- rayPointVector ray1.line.through ray0.line.v
            pure (RayRayRayIntersection ray)
        | pointUpon line.through ray1 -> Flex.do
            _ <- toward line.v ray1.line.v
            ray <- rayPointVector ray0.line.through line.v
            pure (RayRayRayIntersection ray)
        | otherwise -> Nothing
      LineLinePointIntersection p
        | pointUpon p ray0 && pointUpon p ray1 -> Just (RayRayPointIntersection p)
        | otherwise -> Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray n x) (Segment n x)
  where
  data Intersect (Ray n x) (Segment n x)
    = RaySegmentPointIntersection (Point n x)
    | RaySegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x -> Segment n x -> Maybe (Intersect (Ray n x) (Segment n x))
  intersection ray seg =
    intersection ray.line seg >>= \case
      LineSegmentPointIntersection p -> Flex.do
        guard (pointUpon p ray)
        pure (RaySegmentPointIntersection p)
      LineSegmentSegmentIntersection _
        | pointUpon seg.start ray && pointUpon seg.end ray ->
            Just (RaySegmentSegmentIntersection seg)
        | Just _ <- pointUpon ray.line.through seg ->
            morphism
              RaySegmentSegmentIntersection
              ( segment Toward ray.line.through Flex.do
                  largestInDirection
                    ray.line.v
                    (seg.start - ray.line.through)
                    (seg.end - ray.line.through)
              )
        | otherwise -> Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Segment n x) (Ray n x)
  where
  data Intersect (Segment n x) (Ray n x)
    = SegmentRayPointIntersection (Point n x)
    | SegmentRaySegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Ray n x -> Maybe (Intersect (Segment n x) (Ray n x))
  intersection seg ray =
    intersection ray.line seg >>= \case
      LineSegmentPointIntersection p -> Flex.do
        guard (pointUpon p ray)
        pure (SegmentRayPointIntersection p)
      LineSegmentSegmentIntersection _
        | pointUpon seg.start ray && pointUpon seg.end ray ->
            Just (SegmentRaySegmentIntersection seg)
        | Just _ <- pointUpon ray.line.through seg ->
            morphism
              SegmentRaySegmentIntersection
              ( segment Toward ray.line.through Flex.do
                  largestInDirection
                    ray.line.v
                    (seg.start - ray.line.through)
                    (seg.end - ray.line.through)
              )
        | otherwise -> Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Segment n x)
  where
  data Intersect (Segment n x) (Segment n x)
    = SegmentSegmentPointIntersection (Point n x)
    | SegmentSegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Segment n x -> Maybe (Intersect (Segment n x) (Segment n x))
  intersection seg0 seg1 =
    intersection seg0.line seg1.line >>= \case
      LineLineLineIntersection _ -> morphism SegmentSegmentSegmentIntersection Flex.do
        intersect seg0.interval seg1.interval >>= \case
          s :--: e -> segment seg0.direction s e
          _ -> nil
      LineLinePointIntersection p -> Flex.do
        guard (Meridian p `within` seg0.interval && Meridian p `within` seg1.interval)
        pure (SegmentSegmentPointIntersection p)

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  Intersection (Point n x) (Sphere n x)
  where
  newtype Intersect (Point n x) (Sphere n x)
    = PointSpherePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Sphere n x -> Maybe (Intersect (Point n x) (Sphere n x))
  intersection p sphere =
    guard (pointUpon p sphere) >> pure (PointSpherePointIntersection p)

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  Intersection (Sphere n x) (Point n x)
  where
  newtype Intersect (Sphere n x) (Point n x)
    = SpherePointPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x -> Point n x -> Maybe (Intersect (Sphere n x) (Point n x))
  intersection sphere p =
    guard (pointUpon p sphere) >> pure (SpherePointPointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Line n x) (Sphere n x)
  where
  data Intersect (Line n x) (Sphere n x)
    = LineSphereTangentIntersection (Point n x)
    | LineSphereTwoPointIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Sphere n x -> Maybe (Intersect (Line n x) (Sphere n x))
  intersection line sphere = Flex.do
    let Point cq = sphere.centre - line.through
        ScalarV a = quadrance line.v
        ScalarV h = line.v <•> cq
        ScalarV c = quadrance cq - join (*) (ScalarV sphere.radius)
        discrim = join (*) h - a * c
    guard (discrim >= zero)
    pure
      if discrim == zero
        then LineSphereTangentIntersection (lineAt line (h / a))
        else
          let sd = 2 √ discrim
              rt1 = (h - sd) / a
              rt2 = (h + sd) / a
           in LineSphereTwoPointIntersection (lineAt line rt1) (lineAt line rt2)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Sphere n x) (Line n x)
  where
  data Intersect (Sphere n x) (Line n x)
    = SphereLineTangentIntersection (Point n x)
    | SphereLineTwoPointIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x -> Line n x -> Maybe (Intersect (Sphere n x) (Line n x))
  intersection sphere line = Flex.do
    let Point cq = sphere.centre - line.through
        ScalarV a = quadrance line.v
        ScalarV h = line.v <•> cq
        ScalarV c = quadrance cq - join (*) (ScalarV sphere.radius)
        discrim = join (*) h - a * c
    guard (discrim >= zero)
    if discrim == zero
      then Just (SphereLineTangentIntersection (lineAt line (h / a)))
      else pure Flex.do
        let sd = 2 √ discrim
            rt1 = (h - sd) / a
            rt2 = (h + sd) / a
        SphereLineTwoPointIntersection (lineAt line rt1) (lineAt line rt2)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Segment n x) (Sphere n x)
  where
  data Intersect (Segment n x) (Sphere n x)
    = SegmentSphereTangentIntersection (Point n x)
    | SegmentSpherePointIntersection (Point n x)
    | SegmentSphereTwoPointIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Sphere n x -> Maybe (Intersect (Segment n x) (Sphere n x))
  intersection seg sphere =
    intersection seg.line sphere >>= \case
      LineSphereTangentIntersection p ->
        pointUpon p seg >> pure (SegmentSphereTangentIntersection p)
      LineSphereTwoPointIntersection p q
        | Just _ <- pointUpon p seg
        , Just _ <- pointUpon q seg ->
            pure (SegmentSphereTwoPointIntersection p q)
        | Just _ <- pointUpon p seg ->
            pure (SegmentSpherePointIntersection p)
        | Just _ <- pointUpon q seg ->
            pure (SegmentSpherePointIntersection q)
        | otherwise -> nil

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Sphere n x) (Segment n x)
  where
  data Intersect (Sphere n x) (Segment n x)
    = SphereSegmentTangentIntersection (Point n x)
    | SphereSegmentPointIntersection (Point n x)
    | SphereSegmentTwoPointIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x ->
    Segment n x ->
    Maybe (Intersect (Sphere n x) (Segment n x))
  intersection sphere seg =
    intersection sphere seg.line >>= \case
      SphereLineTangentIntersection p ->
        pointUpon p seg >> pure (SphereSegmentTangentIntersection p)
      SphereLineTwoPointIntersection p q
        | Just _ <- pointUpon p seg
        , Just _ <- pointUpon q seg ->
            pure (SphereSegmentTwoPointIntersection p q)
        | Just _ <- pointUpon p seg ->
            pure (SphereSegmentPointIntersection p)
        | Just _ <- pointUpon q seg ->
            pure (SphereSegmentPointIntersection q)
        | otherwise -> nil

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Point n x) (Ball n x)
  where
  data Intersect (Point n x) (Ball n x)
    = PointBallIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Ball n x -> Maybe (Intersect (Point n x) (Ball n x))
  intersection p ball = guard (pointUpon p ball) >> pure (PointBallIntersection p)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Ball n x) (Point n x)
  where
  data Intersect (Ball n x) (Point n x)
    = BallPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ball n x -> Point n x -> Maybe (Intersect (Ball n x) (Point n x))
  intersection ball p = guard (pointUpon p ball) >> pure (BallPointIntersection p)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Line n x) (Ball n x)
  where
  data Intersect (Line n x) (Ball n x)
    = LineBallTangentIntersection (Point n x)
    | LineBallSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Ball n x -> Maybe (Intersect (Line n x) (Ball n x))
  intersection line (Ball sphere) =
    intersection line sphere >>= \case
      LineSphereTwoPointIntersection p q ->
        morphism LineBallSegmentIntersection (segment Toward p q)
      LineSphereTangentIntersection p -> pure (LineBallTangentIntersection p)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Ball n x) (Line n x)
  where
  data Intersect (Ball n x) (Line n x)
    = BallLineTangentIntersection (Point n x)
    | BallLineSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection :: Ball n x -> Line n x -> Maybe (Intersect (Ball n x) (Line n x))
  intersection (Ball sphere) line =
    intersection line sphere >>= \case
      LineSphereTwoPointIntersection p q ->
        morphism BallLineSegmentIntersection (segment Toward p q)
      LineSphereTangentIntersection p -> Just (BallLineTangentIntersection p)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Segment n x) (Ball n x)
  where
  data Intersect (Segment n x) (Ball n x)
    = SegmentBallTangentIntersection (Point n x)
    | SegmentBallEndpointIntersection (Point n x)
    | SegmentBallSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Ball n x -> Maybe (Intersect (Segment n x) (Ball n x))
  intersection seg0 ball =
    intersection seg0.line ball >>= \case
      LineBallSegmentIntersection seg1 ->
        intersect seg0.interval seg1.interval >>= \case
          l :--: u
            | l == u -> pure (SegmentBallEndpointIntersection l)
            | otherwise -> morphism SegmentBallSegmentIntersection (segment Toward l u)
          _ -> error "infinite start/end in intersection"
      LineBallTangentIntersection p ->
        pointUpon p seg0 >> pure (SegmentBallTangentIntersection p)

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Ball n x) (Segment n x)
  where
  data Intersect (Ball n x) (Segment n x)
    = BallSegmentTangentIntersection (Point n x)
    | BallSegmentEndpointIntersection (Point n x)
    | BallSegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ball n x -> Segment n x -> Maybe (Intersect (Ball n x) (Segment n x))
  intersection ball seg0 =
    intersection ball seg0.line >>= \case
      BallLineSegmentIntersection seg1 ->
        intersect seg0.interval seg1.interval >>= \case
          l :--: u
            | l == u -> pure (BallSegmentEndpointIntersection l)
            | otherwise -> morphism BallSegmentSegmentIntersection (segment Toward l u)
          _ -> error "infinite start/end in intersection"
      BallLineTangentIntersection p -> Flex.do
        pointUpon p seg0 >> pure (BallSegmentTangentIntersection p)

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Point n x) (Plane n x)
  where
  data Intersect (Point n x) (Plane n x)
    = PointPlaneIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Plane n x -> Maybe (Intersect (Point n x) (Plane n x))
  intersection p plane =
    guard (pointUpon p plane) >> pure (PointPlaneIntersection p)

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Plane n x) (Point n x)
  where
  data Intersect (Plane n x) (Point n x)
    = PlanePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Plane n x -> Point n x -> Maybe (Intersect (Plane n x) (Point n x))
  intersection plane p =
    guard (pointUpon p plane) >> pure (PlanePointIntersection p)

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Line n x) (Plane n x)
  where
  data Intersect (Line n x) (Plane n x)
    = LinePlanePointIntersection (Point n x)
    | LinePlaneLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Plane n x -> Maybe (Intersect (Line n x) (Plane n x))
  intersection line plane = Flex.do
    let tt = line.through -. plane.through
        tt' = projection plane.direction0 tt + projection plane.direction1 tt
        [w0, w1] = orthogonalize [plane.direction0, plane.direction1]
        l = projection w0 line.v + projection w1 line.v
    if
      | quadrance tt == zero && l /= line.v ->
          pure (LinePlanePointIntersection line.through)
      | tt == tt' -> pure (LinePlaneLineIntersection line)
      | l == line.v -> nil
      | otherwise -> Flex.do
          sys <-
            uncolumns @n @3 [negative line.v, plane.direction0, plane.direction1]
          let rs = rows sys
              xs = orthogonalize rs
          case List.filter
            ((zero /=) . quadrance . snd)
            (List.zip [0 ..] xs) of
            [] -> nil
            [_] -> pure (LinePlaneLineIntersection line)
            [_, _] -> pure (LinePlaneLineIntersection line)
            (i, _) : (j, _) : (k, _) : _ -> Flex.do
              r <- unrows @3 @3 [rs List.!! i, rs List.!! j, rs List.!! k]
              guard (determinant r /= zero)
              let x = system r do
                    V3
                      do line.through.v ! from i - plane.through.v ! from i
                      do line.through.v ! from j - plane.through.v ! from j
                      do line.through.v ! from k - plane.through.v ! from k
              pure (LinePlanePointIntersection (lineAt line (x ! 0)))

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  Intersection (Segment n x) (Plane n x)
  where
  data Intersect (Segment n x) (Plane n x)
    = SegmentPlanePointIntersection (Point n x)
    | SegmentPlaneSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Plane n x -> Maybe (Intersect (Segment n x) (Plane n x))
  intersection seg plane =
    intersection seg.line plane >>= \case
      LinePlaneLineIntersection _ -> pure (SegmentPlaneSegmentIntersection seg)
      LinePlanePointIntersection p ->
        pointUpon p seg >> pure (SegmentPlanePointIntersection p)

instance
  (KnownNat n, Eq x, Absolute x x, Field x, Conjugate x) =>
  Intersection (Plane n x) (Plane n x)
  where
  data Intersect (Plane n x) (Plane n x)
    = PlanePlanePointIntersection (Point n x)
    | PlanePlaneLineIntersection (Line n x)
    | PlanePlanePlaneIntersection (Plane n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Plane n x -> Plane n x -> Maybe (Intersect (Plane n x) (Plane n x))
  intersection plane0 plane1 = Flex.do
    let Point tt = plane0.through - plane1.through
        tt' = projection plane0.direction0 tt + projection plane0.direction1 tt
        dm =
          projection plane0.direction0 plane1.direction0
            + projection plane0.direction1 plane1.direction0
        dn =
          projection plane0.direction0 plane1.direction1
            + projection plane0.direction1 plane1.direction1
    if
      | quadrance tt == zero && dm /= plane1.direction0 && dn /= plane1.direction1 ->
          pure (PlanePlanePointIntersection plane0.through)
      | quadrance tt == zero && dm /= plane1.direction0 ->
          morphism
            PlanePlaneLineIntersection
            (linePointVector plane0.through plane0.direction0)
      | quadrance tt == zero && dn /= plane1.direction1 ->
          morphism
            PlanePlaneLineIntersection
            (linePointVector plane0.through plane1.direction1)
      | tt == tt' && dm == plane1.direction0 && dn == plane1.direction1 ->
          pure (PlanePlanePlaneIntersection plane0)
      | dm == plane1.direction0 && dn == plane1.direction1 -> nil
      | otherwise -> Flex.do
          let a0 = plane0.through.v
              a1 = a0 - plane0.direction0
              a2 = a0 - plane0.direction1
              b0 = plane1.through.v
              b1 = b0 - plane1.direction0
              b2 = b0 - plane1.direction1
          sys <- uncolumns @n @4 [a1 - a0, a2 - a1, b0 - b1, b0 - b2]
          let rs = rows sys
              xs = orthogonalize rs
          case List.filter
            ((zero /=) . quadrance . snd)
            (List.zip [0 ..] xs) of
            [] -> Nothing
            [_] -> Just (PlanePlanePlaneIntersection plane0)
            [_, _] -> Just (PlanePlanePlaneIntersection plane0)
            [(i, _), (j, _), (k, _)] -> Flex.do
              let a03 = Point Flex.do
                    V3
                      (plane0.through.v ! from i)
                      (plane0.through.v ! from j)
                      (plane0.through.v ! from k)
                  ad0 =
                    V3
                      (plane0.direction0 ! from i)
                      (plane0.direction0 ! from j)
                      (plane0.direction0 ! from k)
                  ad1 =
                    V3
                      (plane0.direction1 ! from i)
                      (plane0.direction1 ! from j)
                      (plane0.direction1 ! from k)
                  n0 = ad0 >< ad1
                  b03 = Point Flex.do
                    V3
                      (plane1.through.v ! from i)
                      (plane1.through.v ! from j)
                      (plane1.through.v ! from k)
                  bd0 =
                    V3
                      (plane1.direction0 ! from i)
                      (plane1.direction0 ! from j)
                      (plane1.direction0 ! from k)
                  bd1 =
                    V3
                      (plane1.direction1 ! from i)
                      (plane1.direction1 ! from j)
                      (plane1.direction1 ! from k)
                  n1 = bd0 >< bd1
                  dir = n0 >< n1
                  dir' = vn @n \n -> if n `List.elem` morphism from [i, j, k] then dir ! n else one
              a <- planePointVectors a03 ad0 ad1
              b <- planePointVectors b03 bd0 bd1
              let d0 = planeEquation a ! 3
                  d1 = planeEquation b ! 3
                  p :: V 3 x =
                    ( ((d0 * (quadrance n1).unScalar) - (d1 * (n0 <•> n1).unScalar)) *. n0
                        + ((d1 * (quadrance n0).unScalar) - (d0 * (n0 <•> n1).unScalar)) *. n1 ::
                        V 3 x
                    )
                      /. (quadrance n0 * quadrance n1 - join (*) (n0 <•> n1))
                  p' = vn @n \n -> if n `List.elem` morphism from [i, j, k] then p ! n else zero
              morphism PlanePlaneLineIntersection (linePointVector (Point p') dir')
            (i, _) : (j, _) : (k, _) : (l, _) : _ -> Flex.do
              r <- unrows @4 @4 [rs List.!! i, rs List.!! j, rs List.!! k, rs List.!! l]
              guard (determinant r /= zero)
              let x =
                    system
                      r
                      ( V4
                          ((a0 - b0) ! from i)
                          ((a0 - b0) ! from j)
                          ((a0 - b0) ! from k)
                          ((a0 - b0) ! from l)
                      )
              pure (PlanePlanePointIntersection (planeAt plane0 (x ! 0) (x ! 1)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  PointUpon (Polygon x) 2 x
  where
  pointUpon :: Point 2 x -> Polygon x -> Bool
  pointUpon p poly =
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        Just ray = Flex.do
          rayPointVector
            p
            if p == centroid poly then V2 one zero else p -. centroid poly
        intersections = Set.fromList (justs (intersection ray) segs)
     in any (isJust . pointUpon p) segs || odd (Set.size intersections)

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Point 2 x) (Polygon x)
  where
  newtype Intersect (Point 2 x) (Polygon x)
    = PointPolygonIntersection (Point 2 x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point 2 x ->
    Polygon x ->
    Maybe (Intersect (Point 2 x) (Polygon x))
  intersection p poly =
    guard (pointUpon p poly) >> pure (PointPolygonIntersection p)

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon x) (Point 2 x)
  where
  newtype Intersect (Polygon x) (Point 2 x)
    = PolygonPointIntersection (Point 2 x)
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon x ->
    Point 2 x ->
    Maybe (Intersect (Polygon x) (Point 2 x))
  intersection poly p =
    guard (pointUpon p poly) >> pure (PolygonPointIntersection p)

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Line 2 x) (Polygon x)
  where
  data Intersect (Line 2 x) (Polygon x)
    = LinePolygonIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Line 2 x ->
    Polygon x ->
    Maybe (Intersect (Line 2 x) (Polygon x))
  intersection line poly = Flex.do
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection line) segs)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment Toward p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ( (morphism LineSegmentSegmentIntersection (maybeToList (segment Toward p q)))
                      <> rest
                  )
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment Toward seg.start seg'.end))
                        <> rest
                    )
              | otherwise ->
                  Right seg : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentPointIntersection p
            : LineSegmentPointIntersection q
            : rest
              | p == q ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest)
              | Just seg' <- segment Toward p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | Just _ <- pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
    guard (not (List.null intersections))
    pure (LinePolygonIntersection (happenings intersections))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon x) (Line 2 x)
  where
  data Intersect (Polygon x) (Line 2 x)
    = PolygonLineIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon x ->
    Line 2 x ->
    Maybe (Intersect (Polygon x) (Line 2 x))
  intersection poly line = Flex.do
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection line) segs)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment Toward p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ( (morphism LineSegmentSegmentIntersection (maybeToList (segment Toward p q)))
                      <> rest
                  )
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment Toward seg.start seg'.end))
                        <> rest
                    )
              | otherwise ->
                  Right seg : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentPointIntersection p
            : LineSegmentPointIntersection q
            : rest
              | p == q ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest)
              | Just seg' <- segment Toward p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | Just _ <- pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
    guard (not (List.null intersections))
    pure (PolygonLineIntersection (happenings intersections))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Segment 2 x) (Polygon x)
  where
  data Intersect (Segment 2 x) (Polygon x)
    = SegmentPolygonIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Segment 2 x ->
    Polygon x ->
    Maybe (Intersect (Segment 2 x) (Polygon x))
  intersection seg poly = Flex.do
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection seg.line) segs)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment Toward p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ( (morphism LineSegmentSegmentIntersection (maybeToList (segment Toward p q)))
                      <> rest
                  )
          LineSegmentSegmentIntersection seg'
            : LineSegmentSegmentIntersection seg''
            : rest
              | seg'.end == seg''.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment Toward seg'.start seg''.end))
                        <> rest
                    )
              | otherwise ->
                  Right seg' : happenings (LineSegmentSegmentIntersection seg'' : rest)
          LineSegmentSegmentIntersection seg'
            : LineSegmentPointIntersection p
            : LineSegmentPointIntersection q
            : rest
              | p == q ->
                  happenings
                    (LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection p : rest)
              | Just seg'' <- segment Toward p q
              , pointUpon (midpoint seg'') poly ->
                  happenings
                    ( LineSegmentSegmentIntersection seg'
                        : LineSegmentSegmentIntersection seg''
                        : rest
                    )
              | Just _ <- pointUpon p seg' ->
                  happenings
                    (LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg'
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection p : rest
            | Just _ <- pointUpon p seg' ->
                happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Right seg' : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg' : rest
            | Just _ <- pointUpon p seg' ->
                happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onSegment = \case
          Left p -> pointUpon p seg >> pure (Left p)
          Right s ->
            intersection seg s >>= \case
              SegmentSegmentPointIntersection p -> pointUpon p seg >> pure (Right s)
              SegmentSegmentSegmentIntersection s' -> pure (Right s')
    guard (not (List.null intersections))
    pure (SegmentPolygonIntersection (justs onSegment (happenings intersections)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon x) (Segment 2 x)
  where
  data Intersect (Polygon x) (Segment 2 x)
    = PolygonSegmentIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon x ->
    Segment 2 x ->
    Maybe (Intersect (Polygon x) (Segment 2 x))
  intersection poly seg = Flex.do
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection seg.line) segs)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q ->
                happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment Toward p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ( (morphism LineSegmentSegmentIntersection (maybeToList (segment Toward p q)))
                      <> rest
                  )
          LineSegmentSegmentIntersection seg'
            : LineSegmentSegmentIntersection seg''
            : rest
              | seg'.end == seg''.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment Toward seg'.start seg''.end))
                        <> rest
                    )
              | otherwise ->
                  Right seg' : happenings (LineSegmentSegmentIntersection seg'' : rest)
          LineSegmentSegmentIntersection seg'
            : LineSegmentPointIntersection p
            : LineSegmentPointIntersection q
            : rest
              | p == q ->
                  happenings
                    (LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection p : rest)
              | Just seg'' <- segment Toward p q
              , pointUpon (midpoint seg'') poly ->
                  happenings
                    ( LineSegmentSegmentIntersection seg'
                        : LineSegmentSegmentIntersection seg''
                        : rest
                    )
              | Just _ <- pointUpon p seg' ->
                  happenings
                    (LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg'
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection p : rest
            | Just _ <- pointUpon p seg' ->
                happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Right seg' : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg' : rest
            | Just _ <- pointUpon p seg' ->
                happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection seg' : rest -> Right seg' : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onSegment = \case
          Left p -> pointUpon p seg >> pure (Left p)
          Right s ->
            intersection seg s >>= \case
              SegmentSegmentPointIntersection p -> pointUpon p seg >> pure (Right s)
              SegmentSegmentSegmentIntersection s' -> pure (Right s')
    guard (not (List.null intersections))
    pure (PolygonSegmentIntersection (justs onSegment (happenings intersections)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray 2 x) (Polygon x)
  where
  data Intersect (Ray 2 x) (Polygon x)
    = RayPolygonIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Ray 2 x ->
    Polygon x ->
    Maybe (Intersect (Ray 2 x) (Polygon x))
  intersection ray poly = Flex.do
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection ray.line) segs)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment Toward p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ( (morphism LineSegmentSegmentIntersection (maybeToList (segment Toward p q)))
                      <> rest
                  )
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment Toward seg.start seg'.end))
                        <> rest
                    )
              | otherwise ->
                  Right seg : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentPointIntersection p
            : LineSegmentPointIntersection q
            : rest
              | p == q ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest)
              | Just seg' <- segment Toward p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | Just _ <- pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onRay = \case
          Left p -> if pointUpon p ray then Just (Left p) else Nothing
          Right s ->
            intersection ray s >>= \case
              RaySegmentPointIntersection p -> if pointUpon p ray then Just (Right s) else Nothing
              RaySegmentSegmentIntersection s' -> Just (Right s')
    guard (not (List.null intersections))
    pure (RayPolygonIntersection (justs onRay (happenings intersections)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon x) (Ray 2 x)
  where
  data Intersect (Polygon x) (Ray 2 x)
    = PolygonRayIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon x ->
    Ray 2 x ->
    Maybe (Intersect (Polygon x) (Ray 2 x))
  intersection poly ray = Flex.do
    let segs = justs (uncurry (segment Toward)) (poly ^.. outerBoundaryEdges)
        intersections = justs (intersection ray.line) segs
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment Toward p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ( (morphism LineSegmentSegmentIntersection (maybeToList (segment Toward p q)))
                      <> rest
                  )
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment Toward seg.start seg'.end))
                        <> rest
                    )
              | otherwise ->
                  Right seg : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentPointIntersection p
            : LineSegmentPointIntersection q
            : rest
              | p == q ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest)
              | Just seg' <- segment Toward p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | Just _ <- pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | Just _ <- pointUpon p seg ->
                happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onRay = \case
          Left p -> Flex.do
            guard (pointUpon p ray)
            pure (Left p)
          Right s ->
            intersection ray s >>= \case
              RaySegmentPointIntersection p -> Flex.do
                guard (pointUpon p ray)
                pure (Right s)
              RaySegmentSegmentIntersection s' -> pure (Right s')
    guard (not (List.null intersections))
    pure (PolygonRayIntersection (justs onRay (happenings intersections)))

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Point n x) (Hyperplane n x)
  where
  newtype Intersect (Point n x) (Hyperplane n x)
    = PointHyperplaneIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Hyperplane n x -> Maybe (Intersect (Point n x) (Hyperplane n x))
  intersection p hy =
    guard (pointUpon p hy) >> pure (PointHyperplaneIntersection p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Hyperplane n x) (Point n x)
  where
  newtype Intersect (Hyperplane n x) (Point n x)
    = HyperplanePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Hyperplane n x -> Point n x -> Maybe (Intersect (Hyperplane n x) (Point n x))
  intersection hy p =
    guard (pointUpon p hy) >> pure (HyperplanePointIntersection p)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Line n x) (Hyperplane n x)
  where
  data Intersect (Line n x) (Hyperplane n x)
    = LineHyperplanePointIntersection (Point n x)
    | LineHyperplaneLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Hyperplane n x -> Maybe (Intersect (Line n x) (Hyperplane n x))
  intersection line hy = Flex.do
    let dot = line.v <•> hy.normal
        p0 = pointOnHyperplane hy
        l0 = line.through
    if dot == zero
      then Flex.do
        guard (pointUpon line.through hy)
        pure (LineHyperplaneLineIntersection line)
      else
        let ScalarV d = ((p0.v - l0.v) <•> hy.normal) / dot
         in pure (LineHyperplanePointIntersection (line.at d))

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Hyperplane n x) (Line n x)
  where
  data Intersect (Hyperplane n x) (Line n x)
    = HyperplaneLinePointIntersection (Point n x)
    | HyperplaneLineLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Hyperplane n x -> Line n x -> Maybe (Intersect (Hyperplane n x) (Line n x))
  intersection hy line = Flex.do
    let dot = line.v <•> hy.normal
        p0 = pointOnHyperplane hy
        l0 = line.through
    if dot == zero
      then Flex.do
        guard (pointUpon line.through hy)
        pure (HyperplaneLineLineIntersection line)
      else
        let ScalarV d = ((p0.v - l0.v) <•> hy.normal) / dot
         in Just (HyperplaneLinePointIntersection (line.at d))

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Ray n x) (Hyperplane n x)
  where
  data Intersect (Ray n x) (Hyperplane n x)
    = RayHyperplanePointIntersection (Point n x)
    | RayHyperplaneRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x ->
    Hyperplane n x ->
    Maybe (Intersect (Ray n x) (Hyperplane n x))
  intersection ray hy =
    intersection ray.line hy >>= \case
      LineHyperplanePointIntersection p ->
        guard (pointUpon p ray) >> pure (RayHyperplanePointIntersection p)
      LineHyperplaneLineIntersection _ ->
        pure (RayHyperplaneRayIntersection ray)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Hyperplane n x) (Ray n x)
  where
  data Intersect (Hyperplane n x) (Ray n x)
    = HyperplaneRayPointIntersection (Point n x)
    | HyperplaneRayRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Hyperplane n x ->
    Ray n x ->
    Maybe (Intersect (Hyperplane n x) (Ray n x))
  intersection hy ray =
    intersection hy ray.line >>= \case
      HyperplaneLinePointIntersection p ->
        guard (pointUpon p ray) >> pure (HyperplaneRayPointIntersection p)
      HyperplaneLineLineIntersection _ ->
        pure (HyperplaneRayRayIntersection ray)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Segment n x) (Hyperplane n x)
  where
  data Intersect (Segment n x) (Hyperplane n x)
    = SegmentHyperplanePointIntersection (Point n x)
    | SegmentHyperplaneSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x ->
    Hyperplane n x ->
    Maybe (Intersect (Segment n x) (Hyperplane n x))
  intersection seg hy =
    intersection seg.line hy >>= \case
      LineHyperplanePointIntersection p ->
        pointUpon p seg >> pure (SegmentHyperplanePointIntersection p)
      LineHyperplaneLineIntersection _ ->
        pure (SegmentHyperplaneSegmentIntersection seg)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Hyperplane n x) (Segment n x)
  where
  data Intersect (Hyperplane n x) (Segment n x)
    = HyperplaneSegmentPointIntersection (Point n x)
    | HyperplaneSegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Hyperplane n x ->
    Segment n x ->
    Maybe (Intersect (Hyperplane n x) (Segment n x))
  intersection hy seg =
    intersection hy seg.line >>= \case
      HyperplaneLinePointIntersection p ->
        pointUpon p seg >> pure (HyperplaneSegmentPointIntersection p)
      HyperplaneLineLineIntersection _ ->
        pure (HyperplaneSegmentSegmentIntersection seg)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Point n x) (HalfSpace n x)
  where
  data Intersect (Point n x) (HalfSpace n x)
    = PointHalfSpaceIntersectionInterior (Point n x)
    | PointHalfSpaceIntersectionBoundary (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> HalfSpace n x -> Maybe (Intersect (Point n x) (HalfSpace n x))
  intersection p hs = case pointUpon p hs of
    Outside -> nil
    Boundary -> pure (PointHalfSpaceIntersectionBoundary p)
    Inside -> pure (PointHalfSpaceIntersectionInterior p)

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (HalfSpace n x) (Point n x)
  where
  data Intersect (HalfSpace n x) (Point n x)
    = HalfSpacePointIntersectionInterior (Point n x)
    | HalfSpacePointIntersectionBoundary (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    HalfSpace n x -> Point n x -> Maybe (Intersect (HalfSpace n x) (Point n x))
  intersection hs p = case pointUpon p hs of
    Outside -> nil
    Boundary -> pure (HalfSpacePointIntersectionBoundary p)
    Inside -> pure (HalfSpacePointIntersectionInterior p)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Line n x) (HalfSpace n x)
  where
  data Intersect (Line n x) (HalfSpace n x)
    = LineHalfSpaceRayIntersection (Ray n x)
    | LineHalfSpaceLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x ->
    HalfSpace n x ->
    Maybe (Intersect (Line n x) (HalfSpace n x))
  intersection line hs =
    intersection line hs.hyperplane >>= \case
      LineHyperplanePointIntersection p -> case pointUpon @_ @n @x (p +. line.v) hs of
        Outside ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointVector p (negative line.v))
        Boundary ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointVector (p +. line.v) line.v)
        Inside ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointVector p line.v)
      LineHyperplaneLineIntersection l ->
        pure (LineHalfSpaceLineIntersection l)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (HalfSpace n x) (Line n x)
  where
  data Intersect (HalfSpace n x) (Line n x)
    = HalfSpaceLineRayIntersection (Ray n x)
    | HalfSpaceLineLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    HalfSpace n x ->
    Line n x ->
    Maybe (Intersect (HalfSpace n x) (Line n x))
  intersection hs line =
    intersection hs.hyperplane line >>= \case
      HyperplaneLinePointIntersection p -> case pointUpon @_ @n @x (p +. line.v) hs of
        Outside ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointVector p (negative line.v))
        Boundary ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointVector (p +. line.v) line.v)
        Inside ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointVector p line.v)
      HyperplaneLineLineIntersection l ->
        pure (HalfSpaceLineLineIntersection l)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Ray n x) (HalfSpace n x)
  where
  data Intersect (Ray n x) (HalfSpace n x)
    = RayHalfSpacePointIntersection (Point n x)
    | RayHalfSpaceSegmentIntersection (Segment n x)
    | RayHalfSpaceRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x ->
    HalfSpace n x ->
    Maybe (Intersect (Ray n x) (HalfSpace n x))
  intersection ray hs =
    intersection ray.line hs >>= \case
      LineHalfSpaceRayIntersection ray' ->
        intersection ray ray' >>= \case
          RayRayPointIntersection p -> pure (RayHalfSpacePointIntersection p)
          RayRaySegmentIntersection seg -> pure (RayHalfSpaceSegmentIntersection seg)
          RayRayRayIntersection ray'' -> pure (RayHalfSpaceRayIntersection ray'')
      LineHalfSpaceLineIntersection _ -> pure (RayHalfSpaceRayIntersection ray)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (HalfSpace n x) (Ray n x)
  where
  data Intersect (HalfSpace n x) (Ray n x)
    = HalfSpaceRayPointIntersection (Point n x)
    | HalfSpaceRaySegmentIntersection (Segment n x)
    | HalfSpaceRayRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    HalfSpace n x ->
    Ray n x ->
    Maybe (Intersect (HalfSpace n x) (Ray n x))
  intersection hs ray =
    intersection hs ray.line >>= \case
      HalfSpaceLineRayIntersection ray' ->
        intersection ray ray' >>= \case
          RayRayPointIntersection p -> pure (HalfSpaceRayPointIntersection p)
          RayRaySegmentIntersection seg -> pure (HalfSpaceRaySegmentIntersection seg)
          RayRayRayIntersection ray'' -> pure (HalfSpaceRayRayIntersection ray'')
      HalfSpaceLineLineIntersection _ -> pure (HalfSpaceRayRayIntersection ray)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (Segment n x) (HalfSpace n x)
  where
  data Intersect (Segment n x) (HalfSpace n x)
    = SegmentHalfSpaceEndpointIntersection (Point n x)
    | SegmentHalfSpaceSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x ->
    HalfSpace n x ->
    Maybe (Intersect (Segment n x) (HalfSpace n x))
  intersection seg hs =
    intersection seg.line hs >>= \case
      LineHalfSpaceRayIntersection ray ->
        intersection seg ray >>= \case
          SegmentRayPointIntersection p -> pure (SegmentHalfSpaceEndpointIntersection p)
          SegmentRaySegmentIntersection seg' -> pure (SegmentHalfSpaceSegmentIntersection seg')
      LineHalfSpaceLineIntersection _ -> pure (SegmentHalfSpaceSegmentIntersection seg)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
  , Ord x
  , Field x
  , Conjugate x
  , Signed x
  , Absolute x x
  ) =>
  Intersection (HalfSpace n x) (Segment n x)
  where
  data Intersect (HalfSpace n x) (Segment n x)
    = HalfSpaceSegmentEndpointIntersection (Point n x)
    | HalfSpaceSegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    HalfSpace n x ->
    Segment n x ->
    Maybe (Intersect (HalfSpace n x) (Segment n x))
  intersection hs seg =
    intersection hs seg.line >>= \case
      HalfSpaceLineRayIntersection ray ->
        intersection ray seg >>= \case
          RaySegmentPointIntersection p -> pure (HalfSpaceSegmentEndpointIntersection p)
          RaySegmentSegmentIntersection seg' -> pure (HalfSpaceSegmentSegmentIntersection seg')
      HalfSpaceLineLineIntersection _ -> pure (HalfSpaceSegmentSegmentIntersection seg)
