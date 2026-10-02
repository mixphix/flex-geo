{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

module Flex.Geometry.Intersection where

import Flex.Geometry.HalfSpace
import Flex.Geometry.Hyperplane
import Flex.Geometry.Line
import Flex.Geometry.Plane
import Flex.Geometry.Point
import Flex.Geometry.Polygon
import Flex.Geometry.Sphere
import Flex.Math
import Flex.Math.LieBracket
import Flex.Math.Matrix
import Flex.Math.Optics

import Data.Bool
import Data.Either
import Data.Interval
import Data.Kind
import Data.List qualified as List
import Data.Maybe
import Data.Set qualified as Set
import Data.Tuple
import Data.Type.Equality (type (~))
import Data.Type.Ord
import GHC.Err (error)
import GHC.Real (fromIntegral)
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
      || zero `List.elem` orthogonalize [line.through -. a, line.direction]

instance
  (KnownNat n, Eq x, Field x, Conjugate x, Signed x) =>
  PointUpon (Ray n x) n x
  where
  pointUpon :: Point n x -> Ray n x -> Bool
  pointUpon a ray =
    a == ray.line.through || do
      pointUpon a ray.line
        && sameDirection (a -. ray.line.through) ray.line.direction

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  PointUpon (Segment n x) n x
  where
  pointUpon :: Point n x -> Segment n x -> Bool
  pointUpon a s = pointUpon a s.line && Meridian a `within` s.interval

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
          Upward -> case side of
            LT -> Outside
            EQ -> Boundary
            GT -> Inside
          Downward -> case side of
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
  intersection p line
    | pointUpon p line = Just (PointLineIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Line n x) (Point n x)
  where
  newtype Intersect (Line n x) (Point n x)
    = LinePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Point n x -> Maybe (Intersect (Line n x) (Point n x))
  intersection line p
    | pointUpon p line = Just (LinePointIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x) =>
  Intersection (Point n x) (Ray n x)
  where
  newtype Intersect (Point n x) (Ray n x)
    = PointRayIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Ray n x -> Maybe (Intersect (Point n x) (Ray n x))
  intersection p q
    | pointUpon p q = Just (PointRayIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  Intersection (Point n x) (Segment n x)
  where
  newtype Intersect (Point n x) (Segment n x)
    = PointSegmentIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Segment n x -> Maybe (Intersect (Point n x) (Segment n x))
  intersection p seg
    | pointUpon p seg = Just (PointSegmentIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  Intersection (Segment n x) (Point n x)
  where
  newtype Intersect (Segment n x) (Point n x)
    = SegmentPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Point n x -> Maybe (Intersect (Segment n x) (Point n x))
  intersection seg p
    | pointUpon p seg = Just (SegmentPointIntersection p)
    | otherwise = Nothing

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
    | parallel line0 line1 = do
        guard (pointUpon line0.through line1 && pointUpon line1.through line0)
        pure (LineLineLineIntersection line0)
    | otherwise = do
        sys <- uncolumns @n @2 [line0.direction, negative line1.direction]
        let rs = rows sys
            xs = orthogonalize rs
        case List.filter
          ((zero /=) . quadrance . snd)
          (List.zip [0 ..] xs) of
          [] -> Nothing
          [_] -> Just (LineLineLineIntersection line0)
          (i, _) : (j, _) : _ -> do
            r <- unrows @2 @2 [rs List.!! i, rs List.!! j]
            guard (determinant r /= zero)
            let s =
                  negative
                    ( V2
                        (line0.through.v ! fromIntegral i - line1.through.v ! fromIntegral i)
                        (line0.through.v ! fromIntegral j - line1.through.v ! fromIntegral j)
                    )
                x = system r s
            Just (LineLinePointIntersection (lineAt line0 (x ! 0)))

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
  intersection ray line = case intersection ray.line line of
    Just (LineLineLineIntersection _) -> Just (RayLineRayIntersection ray)
    Just (LineLinePointIntersection p)
      | pointUpon p ray -> Just (RayLinePointIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection seg line = case intersection seg.line line of
    Just (LineLineLineIntersection _) -> Just (SegmentLineSegmentIntersection seg)
    Just (LineLinePointIntersection p)
      | pointUpon p seg -> Just (SegmentLinePointIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection line ray = case intersection line ray.line of
    Just (LineLineLineIntersection _) -> Just (LineRayRayIntersection ray)
    Just (LineLinePointIntersection p)
      | pointUpon p ray -> Just (LineRayPointIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection line seg = case intersection line seg.line of
    Just (LineLineLineIntersection _) -> Just (LineSegmentSegmentIntersection seg)
    Just (LineLinePointIntersection p)
      | pointUpon p seg -> Just (LineSegmentPointIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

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
        | pointUpon line.through ray0 && pointUpon line.through ray1 ->
            pure
              if sameDirection ray0.line.direction ray1.line.direction
                then RayRayRayIntersection ray0
                else case segment ray0.line.through ray1.line.through of
                  Nothing -> RayRayPointIntersection ray0.line.through
                  Just seg -> RayRaySegmentIntersection seg
        | pointUpon line.through ray0 -> do
            guard (sameDirection ray0.line.direction ray1.line.direction)
            ray <- rayPointVector ray1.line.through line.direction
            pure (RayRayRayIntersection ray)
        | pointUpon line.through ray1 -> do
            guard (sameDirection ray0.line.direction ray1.line.direction)
            ray <- rayPointVector ray0.line.through line.direction
            pure (RayRayRayIntersection ray)
        | otherwise -> Nothing
      LineLinePointIntersection p
        | pointUpon p ray0 -> Just (RayRayPointIntersection p)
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
      LineSegmentPointIntersection p -> do
        guard (pointUpon p ray)
        pure (RaySegmentPointIntersection p)
      LineSegmentSegmentIntersection _
        | pointUpon seg.start ray && pointUpon seg.end ray ->
            Just (RaySegmentSegmentIntersection seg)
        | pointUpon ray.line.through seg ->
            morphism
              RaySegmentSegmentIntersection
              ( segment ray.line.through do
                  largestInDirection
                    ray.line.direction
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
  intersection seg ray = case intersection ray.line seg of
    Just (LineSegmentPointIntersection p)
      | pointUpon p ray -> Just (SegmentRayPointIntersection p)
      | otherwise -> Nothing
    Just (LineSegmentSegmentIntersection _)
      | pointUpon seg.start ray && pointUpon seg.end ray ->
          Just (SegmentRaySegmentIntersection seg)
      | pointUpon ray.line.through seg ->
          morphism
            SegmentRaySegmentIntersection
            ( segment ray.line.through do
                largestInDirection
                  ray.line.direction
                  (seg.start - ray.line.through)
                  (seg.end - ray.line.through)
            )
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection seg0 seg1 = case intersection seg0.line seg1.line of
    Just (LineLineLineIntersection _) -> case (seg0.interval, seg1.interval) of
      (s0, s1) -> morphism SegmentSegmentSegmentIntersection do
        int <- s0 `intersect` s1
        case int of
          s :--: e -> segment s e
          _ -> Nothing
    Just (LineLinePointIntersection p) -> case (seg0.interval, seg1.interval) of
      (s0, s1)
        | Meridian p `within` s0 && Meridian p `within` s1 ->
            Just (SegmentSegmentPointIntersection p)
        | otherwise -> Nothing
    Nothing -> Nothing

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  Intersection (Point n x) (Sphere n x)
  where
  newtype Intersect (Point n x) (Sphere n x)
    = PointSpherePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Sphere n x -> Maybe (Intersect (Point n x) (Sphere n x))
  intersection p sphere
    | pointUpon p sphere = Just (PointSpherePointIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  Intersection (Sphere n x) (Point n x)
  where
  newtype Intersect (Sphere n x) (Point n x)
    = SpherePointPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x -> Point n x -> Maybe (Intersect (Sphere n x) (Point n x))
  intersection sphere p
    | pointUpon p sphere = Just (SpherePointPointIntersection p)
    | otherwise = Nothing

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
  intersection line sphere = do
    let Point cq = sphere.centre - line.through
        ScalarV a = quadrance line.direction
        ScalarV h = line.direction <•> cq
        ScalarV c = quadrance cq - join (*) (ScalarV sphere.radius)
        discrim = join (*) h - a * c
    guard (discrim >= zero)
    if discrim == zero
      then Just (LineSphereTangentIntersection (lineAt line (h / a)))
      else do
        let sd = 2 √ discrim
            rt1 = (h - sd) / a
            rt2 = (h + sd) / a
        Just (LineSphereTwoPointIntersection (lineAt line rt1) (lineAt line rt2))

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
  intersection sphere line = do
    let Point cq = sphere.centre - line.through
        ScalarV a = quadrance line.direction
        ScalarV h = line.direction <•> cq
        ScalarV c = quadrance cq - join (*) (ScalarV sphere.radius)
        discrim = join (*) h - a * c
    guard (discrim >= zero)
    if discrim == zero
      then Just (SphereLineTangentIntersection (lineAt line (h / a)))
      else do
        let sd = 2 √ discrim
            rt1 = (h - sd) / a
            rt2 = (h + sd) / a
        Just (SphereLineTwoPointIntersection (lineAt line rt1) (lineAt line rt2))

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
  intersection seg sphere = case intersection seg.line sphere of
    Just (LineSphereTangentIntersection p)
      | pointUpon p seg -> Just (SegmentSphereTangentIntersection p)
      | otherwise -> Nothing
    Just (LineSphereTwoPointIntersection p q)
      | pointUpon p seg && pointUpon q seg ->
          Just (SegmentSphereTwoPointIntersection p q)
      | pointUpon p seg -> Just (SegmentSpherePointIntersection p)
      | pointUpon q seg -> Just (SegmentSpherePointIntersection q)
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection sphere seg = case intersection sphere seg.line of
    Just (SphereLineTangentIntersection p)
      | pointUpon p seg -> Just (SphereSegmentTangentIntersection p)
      | otherwise -> Nothing
    Just (SphereLineTwoPointIntersection p q)
      | pointUpon p seg && pointUpon q seg ->
          Just (SphereSegmentTwoPointIntersection p q)
      | pointUpon p seg -> Just (SphereSegmentPointIntersection p)
      | pointUpon q seg -> Just (SphereSegmentPointIntersection q)
      | otherwise -> Nothing
    Nothing -> Nothing

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Point n x) (Ball n x)
  where
  data Intersect (Point n x) (Ball n x)
    = PointBallIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Ball n x -> Maybe (Intersect (Point n x) (Ball n x))
  intersection p ball
    | pointUpon p ball = Just (PointBallIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Ball n x) (Point n x)
  where
  data Intersect (Ball n x) (Point n x)
    = BallPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ball n x -> Point n x -> Maybe (Intersect (Ball n x) (Point n x))
  intersection ball p
    | pointUpon p ball = Just (BallPointIntersection p)
    | otherwise = Nothing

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
  intersection line (Ball sphere) = case intersection line sphere of
    Just (LineSphereTwoPointIntersection p q) ->
      morphism LineBallSegmentIntersection (segment p q)
    Just (LineSphereTangentIntersection p) -> Just (LineBallTangentIntersection p)
    Nothing -> Nothing

instance
  (KnownNat n, Ord x, Field x, Root x, Conjugate x) =>
  Intersection (Ball n x) (Line n x)
  where
  data Intersect (Ball n x) (Line n x)
    = BallLineTangentIntersection (Point n x)
    | BallLineSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection :: Ball n x -> Line n x -> Maybe (Intersect (Ball n x) (Line n x))
  intersection (Ball sphere) line = case intersection line sphere of
    Just (LineSphereTwoPointIntersection p q) ->
      morphism BallLineSegmentIntersection (segment p q)
    Just (LineSphereTangentIntersection p) -> Just (BallLineTangentIntersection p)
    Nothing -> Nothing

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
  intersection seg0 ball = case intersection seg0.line ball of
    Just (LineBallSegmentIntersection seg1) -> case (seg0.interval, seg1.interval) of
      (s0, s1) -> case s0 `intersect` s1 of
        Just int
          | fst (lowerBound int) == fst (upperBound int) ->
              Just (suspension e SegmentBallEndpointIntersection e (fst (lowerBound int)))
        Just (l :--: u) -> morphism SegmentBallSegmentIntersection (segment l u)
        _ -> Nothing
       where
        e = error "intersection: infinite segment"
    Just (LineBallTangentIntersection p)
      | pointUpon p seg0 -> Just (SegmentBallTangentIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection ball seg0 = case intersection ball seg0.line of
    Just (BallLineSegmentIntersection seg1) -> case (seg0.interval, seg1.interval) of
      (s0, s1) -> case s0 `intersect` s1 of
        Just int
          | fst (lowerBound int) == fst (upperBound int) ->
              Just (suspension e BallSegmentEndpointIntersection e (fst (lowerBound int)))
        Just (l :--: u) -> morphism BallSegmentSegmentIntersection (segment l u)
        _ -> Nothing
       where
        e = error "intersection: infinite segment"
    Just (BallLineTangentIntersection p)
      | pointUpon p seg0 -> Just (BallSegmentTangentIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Point n x) (Plane n x)
  where
  data Intersect (Point n x) (Plane n x)
    = PointPlaneIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Plane n x -> Maybe (Intersect (Point n x) (Plane n x))
  intersection p plane
    | pointUpon p plane = Just (PointPlaneIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Plane n x) (Point n x)
  where
  data Intersect (Plane n x) (Point n x)
    = PlanePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Plane n x -> Point n x -> Maybe (Intersect (Plane n x) (Point n x))
  intersection plane p
    | pointUpon p plane = Just (PlanePointIntersection p)
    | otherwise = Nothing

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
  intersection line plane = do
    let Point tt = line.through - plane.through
        tt' = projection plane.direction0 tt + projection plane.direction1 tt
        [w0, w1] = orthogonalize [plane.direction0, plane.direction1]
        l = projection w0 line.direction + projection w1 line.direction
    if
      | quadrance tt == zero && l /= line.direction ->
          Just (LinePlanePointIntersection line.through)
      | tt == tt' -> Just (LinePlaneLineIntersection line)
      | l == line.direction -> Nothing
      | otherwise -> do
          sys <-
            uncolumns @n @3 [negative line.direction, plane.direction0, plane.direction1]
          let rs = rows sys
              xs = orthogonalize rs
          case List.filter
            ((zero /=) . quadrance . snd)
            (List.zip [0 ..] xs) of
            [] -> Nothing
            [_] -> Just (LinePlaneLineIntersection line)
            [_, _] -> Just (LinePlaneLineIntersection line)
            (i, _) : (j, _) : (k, _) : _ -> do
              r <- unrows @3 @3 [rs List.!! i, rs List.!! j, rs List.!! k]
              guard (determinant r /= zero)
              let x =
                    system
                      r
                      ( V3
                          (line.through.v ! fromIntegral i - plane.through.v ! fromIntegral i)
                          (line.through.v ! fromIntegral j - plane.through.v ! fromIntegral j)
                          (line.through.v ! fromIntegral k - plane.through.v ! fromIntegral k)
                      )
              Just (LinePlanePointIntersection (lineAt line (x ! 0)))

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
  intersection seg plane = case intersection seg.line plane of
    Just (LinePlaneLineIntersection _) -> Just (SegmentPlaneSegmentIntersection seg)
    Just (LinePlanePointIntersection p)
      | pointUpon p seg -> Just (SegmentPlanePointIntersection p)
      | otherwise -> Nothing
    Nothing -> Nothing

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
  intersection plane0 plane1 = do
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
          Just (PlanePlanePointIntersection plane0.through)
      | quadrance tt == zero && dm /= plane1.direction0 ->
          morphism
            PlanePlaneLineIntersection
            (linePointVector plane0.through plane0.direction0)
      | quadrance tt == zero && dn /= plane1.direction1 ->
          morphism
            PlanePlaneLineIntersection
            (linePointVector plane0.through plane1.direction1)
      | tt == tt' && dm == plane1.direction0 && dn == plane1.direction1 ->
          Just (PlanePlanePlaneIntersection plane0)
      | dm == plane1.direction0 && dn == plane1.direction1 -> Nothing
      | otherwise -> do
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
            [(i, _), (j, _), (k, _)] -> do
              let a03 = Point do
                    V3
                      (plane0.through.v ! fromIntegral i)
                      (plane0.through.v ! fromIntegral j)
                      (plane0.through.v ! fromIntegral k)
                  ad0 =
                    V3
                      (plane0.direction0 ! fromIntegral i)
                      (plane0.direction0 ! fromIntegral j)
                      (plane0.direction0 ! fromIntegral k)
                  ad1 =
                    V3
                      (plane0.direction1 ! fromIntegral i)
                      (plane0.direction1 ! fromIntegral j)
                      (plane0.direction1 ! fromIntegral k)
                  n0 = ad0 >< ad1
                  b03 = Point do
                    V3
                      (plane1.through.v ! fromIntegral i)
                      (plane1.through.v ! fromIntegral j)
                      (plane1.through.v ! fromIntegral k)
                  bd0 =
                    V3
                      (plane1.direction0 ! fromIntegral i)
                      (plane1.direction0 ! fromIntegral j)
                      (plane1.direction0 ! fromIntegral k)
                  bd1 =
                    V3
                      (plane1.direction1 ! fromIntegral i)
                      (plane1.direction1 ! fromIntegral j)
                      (plane1.direction1 ! fromIntegral k)
                  n1 = bd0 >< bd1
                  dir = n0 >< n1
                  dir' = vn @n \n -> if n `List.elem` morphism fromIntegral [i, j, k] then dir ! n else one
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
                  p' = vn @n \n -> if n `List.elem` morphism fromIntegral [i, j, k] then p ! n else zero
              morphism PlanePlaneLineIntersection (linePointVector (Point p') dir')
            (i, _) : (j, _) : (k, _) : (l, _) : _ -> do
              r <- unrows @4 @4 [rs List.!! i, rs List.!! j, rs List.!! k, rs List.!! l]
              guard (determinant r /= zero)
              let x =
                    system
                      r
                      ( V4
                          ((a0 - b0) ! fromIntegral i)
                          ((a0 - b0) ! fromIntegral j)
                          ((a0 - b0) ! fromIntegral k)
                          ((a0 - b0) ! fromIntegral l)
                      )
              Just (PlanePlanePointIntersection (planeAt plane0 (x ! 0) (x ! 1)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  PointUpon (Polygon (Point 2 x)) 2 x
  where
  pointUpon :: Point 2 x -> Polygon (Point 2 x) -> Bool
  pointUpon p poly =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        Just ray = do
          rayPointVector
            p
            if p == centroid poly then V2 one zero else p -. centroid poly
        intersections = Set.fromList (justs (intersection ray) segments)
     in any (pointUpon p) segments || odd (Set.size intersections)

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Point 2 x) (Polygon (Point 2 x))
  where
  newtype Intersect (Point 2 x) (Polygon (Point 2 x))
    = PointPolygonIntersection (Point 2 x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point 2 x ->
    Polygon (Point 2 x) ->
    Maybe (Intersect (Point 2 x) (Polygon (Point 2 x)))
  intersection p poly
    | pointUpon p poly = Just (PointPolygonIntersection p)
    | otherwise = Nothing

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon (Point 2 x)) (Point 2 x)
  where
  newtype Intersect (Polygon (Point 2 x)) (Point 2 x)
    = PolygonPointIntersection (Point 2 x)
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon (Point 2 x) ->
    Point 2 x ->
    Maybe (Intersect (Polygon (Point 2 x)) (Point 2 x))
  intersection poly p
    | pointUpon p poly = Just (PolygonPointIntersection p)
    | otherwise = Nothing

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Line 2 x) (Polygon (Point 2 x))
  where
  data Intersect (Line 2 x) (Polygon (Point 2 x))
    = LinePolygonIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Line 2 x ->
    Polygon (Point 2 x) ->
    Maybe (Intersect (Line 2 x) (Polygon (Point 2 x)))
  intersection line poly =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection line) segments)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ((morphism LineSegmentSegmentIntersection (maybeToList (segment p q))) <> rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment seg.start seg'.end))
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
              | Just seg' <- segment p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
     in if List.null intersections
          then Nothing
          else Just (LinePolygonIntersection (happenings intersections))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon (Point 2 x)) (Line 2 x)
  where
  data Intersect (Polygon (Point 2 x)) (Line 2 x)
    = PolygonLineIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon (Point 2 x) ->
    Line 2 x ->
    Maybe (Intersect (Polygon (Point 2 x)) (Line 2 x))
  intersection poly line =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection line) segments)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ((morphism LineSegmentSegmentIntersection (maybeToList (segment p q))) <> rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment seg.start seg'.end))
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
              | Just seg' <- segment p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
     in if List.null intersections
          then Nothing
          else Just (PolygonLineIntersection (happenings intersections))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Segment 2 x) (Polygon (Point 2 x))
  where
  data Intersect (Segment 2 x) (Polygon (Point 2 x))
    = SegmentPolygonIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Segment 2 x ->
    Polygon (Point 2 x) ->
    Maybe (Intersect (Segment 2 x) (Polygon (Point 2 x)))
  intersection seg poly =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection seg.line) segments)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ((morphism LineSegmentSegmentIntersection (maybeToList (segment p q))) <> rest)
          LineSegmentSegmentIntersection seg'
            : LineSegmentSegmentIntersection seg''
            : rest
              | seg'.end == seg''.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment seg'.start seg''.end))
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
              | Just seg'' <- segment p q
              , pointUpon (midpoint seg'') poly ->
                  happenings
                    ( LineSegmentSegmentIntersection seg'
                        : LineSegmentSegmentIntersection seg''
                        : rest
                    )
              | pointUpon p seg' ->
                  happenings
                    (LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg'
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection p : rest
            | pointUpon p seg' -> happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Right seg' : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg' : rest
            | pointUpon p seg' -> happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onSegment = \case
          Left p -> if pointUpon p seg then Just (Left p) else Nothing
          Right s ->
            intersection seg s >>= \case
              SegmentSegmentPointIntersection p -> if pointUpon p seg then Just (Right s) else Nothing
              SegmentSegmentSegmentIntersection s' -> Just (Right s')
     in if List.null intersections
          then Nothing
          else
            Just (SegmentPolygonIntersection (justs onSegment (happenings intersections)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon (Point 2 x)) (Segment 2 x)
  where
  data Intersect (Polygon (Point 2 x)) (Segment 2 x)
    = PolygonSegmentIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon (Point 2 x) ->
    Segment 2 x ->
    Maybe (Intersect (Polygon (Point 2 x)) (Segment 2 x))
  intersection poly seg =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection seg.line) segments)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ((morphism LineSegmentSegmentIntersection (maybeToList (segment p q))) <> rest)
          LineSegmentSegmentIntersection seg'
            : LineSegmentSegmentIntersection seg''
            : rest
              | seg'.end == seg''.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment seg'.start seg''.end))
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
              | Just seg'' <- segment p q
              , pointUpon (midpoint seg'') poly ->
                  happenings
                    ( LineSegmentSegmentIntersection seg'
                        : LineSegmentSegmentIntersection seg''
                        : rest
                    )
              | pointUpon p seg' ->
                  happenings
                    (LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg'
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg' : LineSegmentPointIntersection p : rest
            | pointUpon p seg' -> happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Right seg' : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg' : rest
            | pointUpon p seg' -> happenings (LineSegmentSegmentIntersection seg' : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg' : rest)
          LineSegmentSegmentIntersection seg' : rest -> Right seg' : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onSegment = \case
          Left p -> if pointUpon p seg then Just (Left p) else Nothing
          Right s ->
            intersection seg s >>= \case
              SegmentSegmentPointIntersection p -> if pointUpon p seg then Just (Right s) else Nothing
              SegmentSegmentSegmentIntersection s' -> Just (Right s')
     in if List.null intersections
          then Nothing
          else
            Just (PolygonSegmentIntersection (justs onSegment (happenings intersections)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray 2 x) (Polygon (Point 2 x))
  where
  data Intersect (Ray 2 x) (Polygon (Point 2 x))
    = RayPolygonIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Ray 2 x ->
    Polygon (Point 2 x) ->
    Maybe (Intersect (Ray 2 x) (Polygon (Point 2 x)))
  intersection ray poly =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection ray.line) segments)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ((morphism LineSegmentSegmentIntersection (maybeToList (segment p q))) <> rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment seg.start seg'.end))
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
              | Just seg' <- segment p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onRay = \case
          Left p -> if pointUpon p ray then Just (Left p) else Nothing
          Right s ->
            intersection ray s >>= \case
              RaySegmentPointIntersection p -> if pointUpon p ray then Just (Right s) else Nothing
              RaySegmentSegmentIntersection s' -> Just (Right s')
     in if List.null intersections
          then Nothing
          else
            Just (RayPolygonIntersection (justs onRay (happenings intersections)))

instance
  (Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Polygon (Point 2 x)) (Ray 2 x)
  where
  data Intersect (Polygon (Point 2 x)) (Ray 2 x)
    = PolygonRayIntersection [Either (Point 2 x) (Segment 2 x)]
    deriving (Eq, Ord, Show)
  intersection ::
    Polygon (Point 2 x) ->
    Ray 2 x ->
    Maybe (Intersect (Polygon (Point 2 x)) (Ray 2 x))
  intersection poly ray =
    let segments = justs (uncurry segment) (poly ^.. outerBoundaryEdges)
        intersections = List.sort (justs (intersection ray.line) segments)
        happenings ::
          [Intersect (Line 2 x) (Segment 2 x)] -> [Either (Point 2 x) (Segment 2 x)]
        happenings = \case
          [] -> []
          LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest
            | p == q -> happenings (LineSegmentPointIntersection p : rest)
            | Just seg' <- segment p q
            , not (pointUpon (midpoint seg') poly) ->
                Left p : happenings (LineSegmentPointIntersection q : rest)
            | otherwise ->
                happenings
                  ((morphism LineSegmentSegmentIntersection (maybeToList (segment p q))) <> rest)
          LineSegmentSegmentIntersection seg
            : LineSegmentSegmentIntersection seg'
            : rest
              | seg.end == seg'.start ->
                  happenings
                    ( morphism
                        LineSegmentSegmentIntersection
                        (maybeToList (segment seg.start seg'.end))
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
              | Just seg' <- segment p q
              , pointUpon (midpoint seg') poly ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentSegmentIntersection seg' : rest)
              | pointUpon p seg ->
                  happenings
                    (LineSegmentSegmentIntersection seg : LineSegmentPointIntersection q : rest)
              | otherwise ->
                  Right seg
                    : happenings
                      (LineSegmentPointIntersection p : LineSegmentPointIntersection q : rest)
          LineSegmentSegmentIntersection seg : LineSegmentPointIntersection p : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Right seg : happenings (LineSegmentPointIntersection p : rest)
          LineSegmentPointIntersection p : LineSegmentSegmentIntersection seg : rest
            | pointUpon p seg -> happenings (LineSegmentSegmentIntersection seg : rest)
            | otherwise -> Left p : happenings (LineSegmentSegmentIntersection seg : rest)
          LineSegmentSegmentIntersection s : rest -> Right s : happenings rest
          LineSegmentPointIntersection p : rest -> Left p : happenings rest
        onRay = \case
          Left p -> do
            guard (pointUpon p ray)
            pure (Left p)
          Right s ->
            intersection ray s >>= \case
              RaySegmentPointIntersection p -> do
                guard (pointUpon p ray)
                pure (Right s)
              RaySegmentSegmentIntersection s' -> pure (Right s')
     in do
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
  intersection p hy
    | pointUpon p hy = Just (PointHyperplaneIntersection p)
    | otherwise = Nothing

instance
  (KnownNat n, Ord x, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Hyperplane n x) (Point n x)
  where
  newtype Intersect (Hyperplane n x) (Point n x)
    = HyperplanePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Hyperplane n x -> Point n x -> Maybe (Intersect (Hyperplane n x) (Point n x))
  intersection hy p
    | pointUpon p hy = Just (HyperplanePointIntersection p)
    | otherwise = Nothing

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
  intersection line hy =
    let dot = line.direction <•> hy.normal
        Point p0 = pointOnHyperplane hy
        Point l0 = line.through
     in if dot == zero
          then do
            guard (pointUpon line.through hy)
            pure (LineHyperplaneLineIntersection line)
          else
            let ScalarV d = ((p0 - l0) <•> hy.normal) / dot
             in Just (LineHyperplanePointIntersection (line.at d))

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
  intersection hy line =
    let dot = line.direction <•> hy.normal
        Point p0 = pointOnHyperplane hy
        Point l0 = line.through
     in if dot == zero
          then do
            guard (pointUpon line.through hy)
            pure (HyperplaneLineLineIntersection line)
          else
            let ScalarV d = ((p0 - l0) <•> hy.normal) / dot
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
      LineHyperplanePointIntersection p
        | pointUpon p ray -> Just (RayHyperplanePointIntersection p)
        | otherwise -> Nothing
      LineHyperplaneLineIntersection _ ->
        Just (RayHyperplaneRayIntersection ray)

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
      HyperplaneLinePointIntersection p
        | pointUpon p ray -> Just (HyperplaneRayPointIntersection p)
        | otherwise -> Nothing
      HyperplaneLineLineIntersection _ ->
        Just (HyperplaneRayRayIntersection ray)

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
      LineHyperplanePointIntersection p
        | pointUpon p seg -> Just (SegmentHyperplanePointIntersection p)
        | otherwise -> Nothing
      LineHyperplaneLineIntersection _ ->
        Just (SegmentHyperplaneSegmentIntersection seg)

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
      HyperplaneLinePointIntersection p
        | pointUpon p seg -> Just (HyperplaneSegmentPointIntersection p)
        | otherwise -> Nothing
      HyperplaneLineLineIntersection _ ->
        Just (HyperplaneSegmentSegmentIntersection seg)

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
    Outside -> Nothing
    Boundary -> Just (PointHalfSpaceIntersectionBoundary p)
    Inside -> Just (PointHalfSpaceIntersectionInterior p)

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
    Outside -> Nothing
    Boundary -> Just (HalfSpacePointIntersectionBoundary p)
    Inside -> Just (HalfSpacePointIntersectionInterior p)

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
      LineHyperplanePointIntersection p -> case pointUpon @_ @n @x (p +. line.direction) hs of
        Outside ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointVector p (negative line.direction))
        Boundary ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointVector (p +. line.direction) line.direction)
        Inside ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointVector p line.direction)
      LineHyperplaneLineIntersection l ->
        Just (LineHalfSpaceLineIntersection l)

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
      HyperplaneLinePointIntersection p -> case pointUpon @_ @n @x (p +. line.direction) hs of
        Outside ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointVector p (negative line.direction))
        Boundary ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointVector (p +. line.direction) line.direction)
        Inside ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointVector p line.direction)
      HyperplaneLineLineIntersection l ->
        Just (HalfSpaceLineLineIntersection l)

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
          RayRayPointIntersection p -> Just (RayHalfSpacePointIntersection p)
          RayRaySegmentIntersection seg -> Just (RayHalfSpaceSegmentIntersection seg)
          RayRayRayIntersection ray'' -> Just (RayHalfSpaceRayIntersection ray'')
      LineHalfSpaceLineIntersection _ -> Just (RayHalfSpaceRayIntersection ray)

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
          RayRayPointIntersection p -> Just (HalfSpaceRayPointIntersection p)
          RayRaySegmentIntersection seg -> Just (HalfSpaceRaySegmentIntersection seg)
          RayRayRayIntersection ray'' -> Just (HalfSpaceRayRayIntersection ray'')
      HalfSpaceLineLineIntersection _ -> Just (HalfSpaceRayRayIntersection ray)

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
          SegmentRayPointIntersection p -> Just (SegmentHalfSpaceEndpointIntersection p)
          SegmentRaySegmentIntersection seg' -> Just (SegmentHalfSpaceSegmentIntersection seg')
      LineHalfSpaceLineIntersection _ -> Just (SegmentHalfSpaceSegmentIntersection seg)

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
          RaySegmentPointIntersection p -> Just (HalfSpaceSegmentEndpointIntersection p)
          RaySegmentSegmentIntersection seg' -> Just (HalfSpaceSegmentSegmentIntersection seg')
      HalfSpaceLineLineIntersection _ -> Just (HalfSpaceSegmentSegmentIntersection seg)
