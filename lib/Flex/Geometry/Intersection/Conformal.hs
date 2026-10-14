{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-duplicate-exports #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

module Flex.Geometry.Intersection.Conformal
  ( PointUpon (Upon, pointUpon)
  , UponSegment (..)
  , UponHalfSpace (..)
  , Intersection (Intersect, intersection)
  , Intersect (..)
  ) where

import Flex.Geometry.HalfSpace
import Flex.Geometry.Hyperplane (Hyperplane, pointOnHyperplane)
import Flex.Geometry.Line
  ( Direction (..)
  , Line
  , Ray
  , Segment
  , largestInDirection
  , rayPointV
  , segment
  , toward
  , data Segment
  )
import Flex.Geometry.Line qualified as Line
import Flex.Geometry.Plane (Plane)
import Flex.Geometry.Plane qualified as Plane
import Flex.Geometry.Point (Point (..))
import Flex.Geometry.Sphere (Ball (Ball), Sphere)
import Flex.Geometry.Sphere qualified as Sphere
import Flex.Math
import Flex.Math.Algebra.Geometric.Conformal
import Flex.Math.Category
import Flex.Math.Category qualified as Flex

import Data.Bool
import Data.Interval
  ( intersect
  , within
  , data (:--:)
  )
import Data.Kind
import Data.Map.Strict qualified as Map
import Data.Maybe
import Data.Semigroup (First (..))
import Data.Type.Equality (type (~))
import Data.Type.Ord
import GHC.TypeNats
import Text.Show (Show (..))

class PointUpon geo n x | geo -> n x where
  type Upon geo :: Type
  type Upon geo = Bool
  pointUpon :: Point n x -> geo -> Upon geo

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  PointUpon (Line n x) n x
  where
  pointUpon :: Point n x -> Line n x -> Bool
  pointUpon p l0 = do
    let x = point p.v
        l = line l0.through.v (l0.through.v + l0.v)
    x `wedge` l == zero

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  PointUpon (Ray n x) n x
  where
  pointUpon :: Point n x -> Ray n x -> Bool
  pointUpon p r = do
    let x = point p.v
        a = point r.line.through.v
        b = point (r.line.through.v + r.line.v)
        l = line r.line.through.v (r.line.through.v + r.line.v)
        forward = (a `dot` b) + (x `dot` a) - (x `dot` b)
    x `wedge` l == zero && maybe False (<= zero) (ungrade0 forward)

data UponSegment
  = AtStart
  | Interior
  | AtEnd
  deriving (Eq, Ord, Show)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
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
  (KnownNat n, Eq x, Ring x, Conjugate x, Division x x x) =>
  PointUpon (Plane n x) n x
  where
  pointUpon :: Point n x -> Plane n x -> Bool
  pointUpon p pl = do
    let x = point p.v
        pl0 = plane pl.through.v (pl.through.v + pl.line0.v) (pl.through.v + pl.line1.v)
    (x `wedge` pl0 == zero)

instance
  (KnownNat n, Eq x, Ring x, Conjugate x, Division x x x) =>
  PointUpon (Sphere n x) n x
  where
  pointUpon :: Point n x -> Sphere n x -> Bool
  pointUpon p s = do
    let x = point p.v
        s0 = sphere s.centre.v s.radius
    (x `wedge` s0 == zero)

instance
  (KnownNat n, Ord x, Root x, Conjugate x) =>
  PointUpon (Ball n x) n x
  where
  pointUpon :: Point n x -> Ball n x -> Bool
  pointUpon p (Ball s) =
    2 √ (p.v <•> s.centre.v).unScalar <= s.radius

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
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Point n x) (Line n x)
  where
  newtype Intersect (Point n x) (Line n x)
    = PointLineIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Line n x -> Maybe (Intersect (Point n x) (Line n x))
  intersection p l =
    guard (pointUpon p l) >> pure (PointLineIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Point n x)
  where
  newtype Intersect (Line n x) (Point n x)
    = LinePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Point n x -> Maybe (Intersect (Line n x) (Point n x))
  intersection l p =
    guard (pointUpon p l) >> pure (LinePointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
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
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Point n x) (Segment n x)
  where
  newtype Intersect (Point n x) (Segment n x)
    = PointSegmentIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Segment n x -> Maybe (Intersect (Point n x) (Segment n x))
  intersection p seg = pointUpon p seg >> pure (PointSegmentIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Point n x)
  where
  newtype Intersect (Segment n x) (Point n x)
    = SegmentPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Point n x -> Maybe (Intersect (Segment n x) (Point n x))
  intersection seg p = pointUpon p seg >> pure (SegmentPointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Line n x)
  where
  data Intersect (Line n x) (Line n x)
    = LineLinePointIntersection (Point n x)
    | LineLineLineIntersection (Line n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Line n x -> Maybe (Intersect (Line n x) (Line n x))
  intersection line0 line1 = do
    let l0 = line line0.through.v (line0.through.v + line0.v)
        l1 = line line1.through.v (line1.through.v + line1.v)
    if scalarMultiple l0 l1
      then pure (LineLineLineIntersection line0)
      else do
        guard (l0 `meet` l1 == zero)
        let l0' = l0 - l1 * l0 * l1
            x' = l0' * origin one * l0'
            x'' = scalar (half one) * (origin one + x')
            x''' = l1 * x'' * l1
            p' = scalar (half one) * (x'' + x''')
        p'n2 <- ungrade0 do join (*) (p' `dot` infinity one)
        let p = scalar (half p'n2) * (p' * infinity one * p')
        p0 <- unpoint p
        pure (LineLinePointIntersection (Point p0))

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
  intersection r l =
    intersection r.line l >>= \case
      LineLineLineIntersection _ -> pure (RayLineRayIntersection r)
      LineLinePointIntersection p ->
        guard (pointUpon p r) >> pure (RayLinePointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Line n x)
  where
  data Intersect (Segment n x) (Line n x)
    = SegmentLinePointIntersection (Point n x)
    | SegmentLineSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Line n x -> Maybe (Intersect (Segment n x) (Line n x))
  intersection seg l =
    intersection seg.line l >>= \case
      LineLineLineIntersection _ -> pure (SegmentLineSegmentIntersection seg)
      LineLinePointIntersection p ->
        pointUpon p seg >> pure (SegmentLinePointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Line n x) (Ray n x)
  where
  data Intersect (Line n x) (Ray n x)
    = LineRayPointIntersection (Point n x)
    | LineRayRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Ray n x -> Maybe (Intersect (Line n x) (Ray n x))
  intersection l r =
    intersection l r.line >>= \case
      LineLineLineIntersection _ -> pure (LineRayRayIntersection r)
      LineLinePointIntersection p -> do
        guard (pointUpon p r) >> pure (LineRayPointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Segment n x)
  where
  data Intersect (Line n x) (Segment n x)
    = LineSegmentPointIntersection (Point n x)
    | LineSegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Segment n x -> Maybe (Intersect (Line n x) (Segment n x))
  intersection l seg =
    intersection l seg.line >>= \case
      LineLineLineIntersection _ -> pure (LineSegmentSegmentIntersection seg)
      LineLinePointIntersection p ->
        pointUpon p seg >> pure (LineSegmentPointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray n x) (Ray n x)
  where
  data Intersect (Ray n x) (Ray n x)
    = RayRayPointIntersection (Point n x)
    | RayRaySegmentIntersection (Segment n x)
    | RayRayRayIntersection (Ray n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x -> Ray n x -> Maybe (Intersect (Ray n x) (Ray n x))
  intersection r0 r1 =
    intersection r0.line r1.line >>= \case
      LineLineLineIntersection l
        | pointUpon l.through r0 && pointUpon l.through r1
        , Just dir <- toward r0.line.v r1.line.v -> pure case dir of
            Toward -> RayRayRayIntersection r0
            Away ->
              let o = (largestInDirection r1.line.v)
                    Flex.do r0.line.through
                    Flex.do r1.line.through
                  i = (largestInDirection r0.line.v)
                    Flex.do r0.line.through
                    Flex.do r1.line.through
               in if o == i
                    then RayRayPointIntersection r0.line.through
                    else RayRaySegmentIntersection (Segment o i)
        | pointUpon l.through r0 -> Flex.do
            _ <- toward l.v r1.line.v
            r <- rayPointV r1.line.through r0.line.v
            pure (RayRayRayIntersection r)
        | pointUpon l.through r1 -> Flex.do
            _ <- toward l.v r1.line.v
            r <- rayPointV r0.line.through l.v
            pure (RayRayRayIntersection r)
        | otherwise -> nil
      LineLinePointIntersection p -> Flex.do
        guard (pointUpon p r0)
        guard (pointUpon p r1)
        pure (RayRayPointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Ray n x) (Segment n x)
  where
  data Intersect (Ray n x) (Segment n x)
    = RaySegmentPointIntersection (Point n x)
    | RaySegmentSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ray n x -> Segment n x -> Maybe (Intersect (Ray n x) (Segment n x))
  intersection r seg =
    intersection r.line seg >>= \case
      LineSegmentPointIntersection p -> Flex.do
        guard (pointUpon p r)
        pure (RaySegmentPointIntersection p)
      LineSegmentSegmentIntersection _
        | pointUpon seg.start r && pointUpon seg.end r ->
            pure (RaySegmentSegmentIntersection seg)
        | Just _ <- pointUpon r.line.through seg ->
            (pure . RaySegmentSegmentIntersection) Flex.do
              Segment
                r.line.through
                (largestInDirection r.line.v seg.start seg.end)
        | otherwise -> nil

instance
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Segment n x) (Ray n x)
  where
  data Intersect (Segment n x) (Ray n x)
    = SegmentRayPointIntersection (Point n x)
    | SegmentRaySegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Ray n x -> Maybe (Intersect (Segment n x) (Ray n x))
  intersection seg r =
    intersection r.line seg >>= \case
      LineSegmentPointIntersection p -> Flex.do
        guard (pointUpon p r)
        pure (SegmentRayPointIntersection p)
      LineSegmentSegmentIntersection _
        | pointUpon seg.start r && pointUpon seg.end r ->
            pure (SegmentRaySegmentIntersection seg)
        | otherwise ->
            pointUpon r.line.through seg >> pure do
              SegmentRaySegmentIntersection
                (Segment r.line.through (largestInDirection r.line.v seg.start seg.end))

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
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
  (KnownNat n, Eq x, Ring x, Conjugate x, Division x x x) =>
  Intersection (Point n x) (Sphere n x)
  where
  newtype Intersect (Point n x) (Sphere n x)
    = PointSpherePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Sphere n x -> Maybe (Intersect (Point n x) (Sphere n x))
  intersection p s =
    guard (pointUpon p s) >> pure (PointSpherePointIntersection p)

instance
  (KnownNat n, Eq x, Ring x, Conjugate x, Division x x x) =>
  Intersection (Sphere n x) (Point n x)
  where
  newtype Intersect (Sphere n x) (Point n x)
    = SpherePointPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x -> Point n x -> Maybe (Intersect (Sphere n x) (Point n x))
  intersection s p =
    guard (pointUpon p s) >> pure (SpherePointPointIntersection p)

instance
  (KnownNat n, Eq x, Root x, Conjugate x, Signed x) =>
  Intersection (Sphere n x) (Sphere n x)
  where
  data Intersect (Sphere n x) (Sphere n x)
    = SphereSpherePointIntersection (Point n x)
    | SphereSphereCircleIntersection (Point n x) x
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x -> Sphere n x -> Maybe (Intersect (Sphere n x) (Sphere n x))
  intersection s0 s1 = Flex.do
    let sp0 = sphere s0.centre.v s0.radius
        sp1 = sphere s1.centre.v s1.radius
        m = sp0 `meet` sp1
    m2 <- ungrade0 (m * m)
    case sign m2 of
      Negative -> nil
      Unsigned ->
        morphism
          (SphereSpherePointIntersection . Point)
          (unpoint (m * infinity one * m))
      Positive -> Flex.do
        p <- unpoint (m * infinity one * m)
        pure (SphereSphereCircleIntersection (Point p) (2 √ m2))

instance
  (KnownNat n, Eq x, Root x, Conjugate x, Signed x) =>
  Intersection (Plane n x) (Sphere n x)
  where
  data Intersect (Plane n x) (Sphere n x)
    = PlaneSpherePointIntersection (Point n x)
    | PlaneSphereCircleIntersection (Point n x) x
    deriving (Eq, Ord, Show)
  intersection ::
    Plane n x -> Sphere n x -> Maybe (Intersect (Plane n x) (Sphere n x))
  intersection pl s = Flex.do
    let pl0 = plane pl.through.v (pl.through.v + pl.line0.v) (pl.through.v + pl.line1.v)
        s0 = sphere s.centre.v s.radius
        m = pl0 `meet` s0
    m2 <- ungrade0 (m * m)
    case sign m2 of
      Negative -> nil
      Unsigned ->
        morphism
          (PlaneSpherePointIntersection . Point)
          (unpoint (m * infinity one * m))
      Positive -> Flex.do
        p <- unpoint (m * infinity one * m)
        pure (PlaneSphereCircleIntersection (Point p) (2 √ m2))

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Sphere n x)
  where
  data Intersect (Line n x) (Sphere n x)
    = LineSpherePointIntersection (Point n x)
    | LineSphereDipoleIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Sphere n x -> Maybe (Intersect (Line n x) (Sphere n x))
  intersection l s = Flex.do
    let l0 = line l.through.v (l.through.v + l.v)
        s0 = sphere s.centre.v s.radius
        m = l0 `meet` s0
    m2 <- ungrade0 (m * m)
    case sign m2 of
      Negative -> nil
      Unsigned ->
        morphism
          (LineSpherePointIntersection . Point)
          (unpoint (m * infinity one * m))
      Positive -> Flex.do
        (p0, p1) <- undipole m
        pure (LineSphereDipoleIntersection (Point p0) (Point p1))

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Sphere n x) (Line n x)
  where
  data Intersect (Sphere n x) (Line n x)
    = SphereLinePointIntersection (Point n x)
    | SphereLineDipoleIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x -> Line n x -> Maybe (Intersect (Sphere n x) (Line n x))
  intersection s l = Flex.do
    let s0 = sphere s.centre.v s.radius
        l0 = line l.through.v (l.through.v + l.v)
        m = s0 `meet` l0
    m2 <- ungrade0 (m * m)
    case sign m2 of
      Negative -> nil
      Unsigned ->
        morphism
          (SphereLinePointIntersection . Point)
          (unpoint (m * infinity one * m))
      Positive -> Flex.do
        (p0, p1) <- undipole m
        pure (SphereLineDipoleIntersection (Point p0) (Point p1))

instance
  (KnownNat n, Ord x, Root x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Sphere n x)
  where
  data Intersect (Segment n x) (Sphere n x)
    = SegmentSpherePointIntersection (Point n x)
    | SegmentSphereDipoleIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Sphere n x -> Maybe (Intersect (Segment n x) (Sphere n x))
  intersection seg s =
    intersection seg.line s >>= \case
      LineSpherePointIntersection p ->
        pointUpon p seg >> pure (SegmentSpherePointIntersection p)
      LineSphereDipoleIntersection p q
        | Just _ <- pointUpon p seg
        , Just _ <- pointUpon q seg ->
            pure (SegmentSphereDipoleIntersection p q)
        | Just _ <- pointUpon p seg ->
            pure (SegmentSpherePointIntersection p)
        | Just _ <- pointUpon q seg ->
            pure (SegmentSpherePointIntersection q)
        | otherwise -> nil

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Sphere n x) (Segment n x)
  where
  data Intersect (Sphere n x) (Segment n x)
    = SphereSegmentPointIntersection (Point n x)
    | SphereSegmentDipoleIntersection (Point n x) (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Sphere n x ->
    Segment n x ->
    Maybe (Intersect (Sphere n x) (Segment n x))
  intersection s seg =
    intersection s seg.line >>= \case
      SphereLinePointIntersection p ->
        pointUpon p seg >> pure (SphereSegmentPointIntersection p)
      SphereLineDipoleIntersection p q
        | Just _ <- pointUpon p seg
        , Just _ <- pointUpon q seg ->
            pure (SphereSegmentDipoleIntersection p q)
        | Just _ <- pointUpon p seg ->
            pure (SphereSegmentPointIntersection p)
        | Just _ <- pointUpon q seg ->
            pure (SphereSegmentPointIntersection q)
        | otherwise -> nil

instance
  (KnownNat n, Ord x, Root x, Conjugate x) =>
  Intersection (Point n x) (Ball n x)
  where
  data Intersect (Point n x) (Ball n x)
    = PointBallIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Ball n x -> Maybe (Intersect (Point n x) (Ball n x))
  intersection p ball = guard (pointUpon p ball) >> pure (PointBallIntersection p)

instance
  (KnownNat n, Ord x, Root x, Conjugate x) =>
  Intersection (Ball n x) (Point n x)
  where
  data Intersect (Ball n x) (Point n x)
    = BallPointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Ball n x -> Point n x -> Maybe (Intersect (Ball n x) (Point n x))
  intersection ball p = guard (pointUpon p ball) >> pure (BallPointIntersection p)

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Line n x) (Ball n x)
  where
  data Intersect (Line n x) (Ball n x)
    = LineBallPointIntersection (Point n x)
    | LineBallSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Line n x -> Ball n x -> Maybe (Intersect (Line n x) (Ball n x))
  intersection l (Ball s) =
    intersection l s >>= \case
      LineSphereDipoleIntersection p q ->
        pure (LineBallSegmentIntersection (Segment p q))
      LineSpherePointIntersection p -> pure (LineBallPointIntersection p)

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Ball n x) (Line n x)
  where
  data Intersect (Ball n x) (Line n x)
    = BallLinePointIntersection (Point n x)
    | BallLineSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection :: Ball n x -> Line n x -> Maybe (Intersect (Ball n x) (Line n x))
  intersection (Ball s) l =
    intersection l s >>= \case
      LineSphereDipoleIntersection p q ->
        pure (BallLineSegmentIntersection (Segment p q))
      LineSpherePointIntersection p -> pure (BallLinePointIntersection p)

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Ball n x)
  where
  data Intersect (Segment n x) (Ball n x)
    = SegmentBallPointIntersection (Point n x)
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
            | otherwise -> pure (SegmentBallSegmentIntersection (Segment l u))
          _ -> nil
      LineBallPointIntersection p ->
        pointUpon p seg0 >> pure (SegmentBallPointIntersection p)

instance
  (KnownNat n, Root x, Conjugate x, Signed x) =>
  Intersection (Ball n x) (Segment n x)
  where
  data Intersect (Ball n x) (Segment n x)
    = BallSegmentPointIntersection (Point n x)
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
            | otherwise -> pure (BallSegmentSegmentIntersection (Segment l u))
          _ -> nil
      BallLinePointIntersection p ->
        pointUpon p seg0 >> pure (BallSegmentPointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Point n x) (Plane n x)
  where
  data Intersect (Point n x) (Plane n x)
    = PointPlaneIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Point n x -> Plane n x -> Maybe (Intersect (Point n x) (Plane n x))
  intersection p pl =
    guard (pointUpon p pl) >> pure (PointPlaneIntersection p)

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  Intersection (Plane n x) (Point n x)
  where
  data Intersect (Plane n x) (Point n x)
    = PlanePointIntersection (Point n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Plane n x -> Point n x -> Maybe (Intersect (Plane n x) (Point n x))
  intersection pl p =
    guard (pointUpon p pl) >> pure (PlanePointIntersection p)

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
  intersection l pl = do
    let pl0 = plane pl.through.v (pl.through.v + pl.line0.v) (pl.through.v + pl.line1.v)
        f0 = point l.through.v `wedge` pl0
        f1 = point (l.through.v + l.v) `wedge` pl0
    if f0 == zero && f1 == zero
      then pure (LinePlaneLineIntersection l)
      else Flex.do
        First (bv, x) <-
          foldWith
            (Ix \bv x -> guard (x /= zero) >> pure (First (bv, x)))
            (unConformal (f1 - f0))
        let t = negative (Map.findWithDefault zero bv (unConformal f0)) / x
        guard (negative f0 == scalar t * (f1 - f0))
        pure (LinePlanePointIntersection (l.at t))

instance
  (KnownNat n, Field x, Conjugate x, Signed x) =>
  Intersection (Segment n x) (Plane n x)
  where
  data Intersect (Segment n x) (Plane n x)
    = SegmentPlanePointIntersection (Point n x)
    | SegmentPlaneSegmentIntersection (Segment n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Segment n x -> Plane n x -> Maybe (Intersect (Segment n x) (Plane n x))
  intersection seg pl =
    intersection seg.line pl >>= \case
      LinePlaneLineIntersection _ -> pure (SegmentPlaneSegmentIntersection seg)
      LinePlanePointIntersection p ->
        pointUpon p seg >> pure (SegmentPlanePointIntersection p)

instance
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
  Intersection (Plane n x) (Plane n x)
  where
  data Intersect (Plane n x) (Plane n x)
    = PlanePlanePointIntersection (Point n x)
    | PlanePlaneLineIntersection (Line n x)
    | PlanePlanePlaneIntersection (Plane n x)
    deriving (Eq, Ord, Show)
  intersection ::
    Plane n x -> Plane n x -> Maybe (Intersect (Plane n x) (Plane n x))
  intersection pl0 pl1 = do
    let plane0 =
          plane pl0.through.v (pl0.through.v + pl0.line0.v) (pl0.through.v + pl0.line1.v)
        plane1 =
          plane pl1.through.v (pl1.through.v + pl1.line0.v) (pl1.through.v + pl1.line1.v)
    if scalarMultiple plane0 plane1
      then pure (PlanePlanePlaneIntersection pl0)
      else do
        let m = dual (grade 2 (plane0 * plane1))
        case unpoint m of
          Just p -> pure (PlanePlanePointIntersection (Point p))
          Nothing -> Flex.do
            let dd = origin (negative one) `lcontr` (infinity one `lcontr` m)
                mhat =
                  origin (negative one)
                    `lcontr` (m - (origin one `wedge` dd `wedge` infinity one))
                p' = dd `lcontr` mhat
            d2 <- ungrade0 (dd * dd)
            guard (d2 /= zero)
            pp <- ungrade0 (p' * p')
            p <- unpoint (origin one + (p' /. d2) + infinity (half pp))
            d <- unpoint (origin one + dd + infinity (half d2))
            morphism PlanePlaneLineIntersection (Line.linePointV (Point p) d)

instance
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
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
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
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
  intersection l hy = Flex.do
    let d0 = l.v <•> hy.normal
        p0 = pointOnHyperplane hy
        l0 = l.through
    if d0 == zero
      then guard (pointUpon l.through hy) >> pure (LineHyperplaneLineIntersection l)
      else
        let ScalarV d = ((p0.v - l0.v) <•> hy.normal) / d0
         in pure (LineHyperplanePointIntersection (l.at d))

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  intersection hy l = Flex.do
    let d0 = l.v <•> hy.normal
        p0 = pointOnHyperplane hy
        l0 = l.through
    if d0 == zero
      then guard (pointUpon l.through hy) >> pure (HyperplaneLineLineIntersection l)
      else
        let ScalarV d = ((p0.v - l0.v) <•> hy.normal) / d0
         in Just (HyperplaneLinePointIntersection (l.at d))

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  intersection r hy =
    intersection r.line hy >>= \case
      LineHyperplanePointIntersection p ->
        guard (pointUpon p r) >> pure (RayHyperplanePointIntersection p)
      LineHyperplaneLineIntersection _ ->
        pure (RayHyperplaneRayIntersection r)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  intersection hy r =
    intersection hy r.line >>= \case
      HyperplaneLinePointIntersection p ->
        guard (pointUpon p r) >> pure (HyperplaneRayPointIntersection p)
      HyperplaneLineLineIntersection _ ->
        pure (HyperplaneRayRayIntersection r)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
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
  (KnownNat n, Field x, Conjugate x, Signed x, Absolute x x) =>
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
  intersection l hs =
    intersection l hs.hyperplane >>= \case
      LineHyperplanePointIntersection p -> case pointUpon @_ @n @x (p +. l.v) hs of
        Outside ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointV p (negative l.v))
        Boundary ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointV (p +. l.v) l.v)
        Inside ->
          morphism
            LineHalfSpaceRayIntersection
            (rayPointV p l.v)
      LineHyperplaneLineIntersection _ ->
        pure (LineHalfSpaceLineIntersection l)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  intersection hs l =
    intersection hs.hyperplane l >>= \case
      HyperplaneLinePointIntersection p -> case pointUpon @_ @n @x (p +. l.v) hs of
        Outside ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointV p (negative l.v))
        Boundary ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointV (p +. l.v) l.v)
        Inside ->
          morphism
            HalfSpaceLineRayIntersection
            (rayPointV p l.v)
      HyperplaneLineLineIntersection _ ->
        pure (HalfSpaceLineLineIntersection l)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  intersection r hs =
    intersection r.line hs >>= \case
      LineHalfSpaceRayIntersection r' ->
        intersection r r' >>= \case
          RayRayPointIntersection p -> pure (RayHalfSpacePointIntersection p)
          RayRaySegmentIntersection seg -> pure (RayHalfSpaceSegmentIntersection seg)
          RayRayRayIntersection r'' -> pure (RayHalfSpaceRayIntersection r'')
      LineHalfSpaceLineIntersection _ -> pure (RayHalfSpaceRayIntersection r)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
  intersection hs r =
    intersection hs r.line >>= \case
      HalfSpaceLineRayIntersection r' ->
        intersection r r' >>= \case
          RayRayPointIntersection p -> pure (HalfSpaceRayPointIntersection p)
          RayRaySegmentIntersection seg -> pure (HalfSpaceRaySegmentIntersection seg)
          RayRayRayIntersection r'' -> pure (HalfSpaceRayRayIntersection r'')
      HalfSpaceLineLineIntersection _ -> pure (HalfSpaceRayRayIntersection r)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
      LineHalfSpaceRayIntersection r ->
        intersection seg r >>= \case
          SegmentRayPointIntersection p -> pure (SegmentHalfSpaceEndpointIntersection p)
          SegmentRaySegmentIntersection seg' -> pure (SegmentHalfSpaceSegmentIntersection seg')
      LineHalfSpaceLineIntersection _ -> pure (SegmentHalfSpaceSegmentIntersection seg)

instance
  ( KnownNat n
  , n >= 1
  , (1 + n) ~ (n + 1)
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
      HalfSpaceLineRayIntersection r ->
        intersection r seg >>= \case
          RaySegmentPointIntersection p -> pure (HalfSpaceSegmentEndpointIntersection p)
          RaySegmentSegmentIntersection seg' -> pure (HalfSpaceSegmentSegmentIntersection seg')
      HalfSpaceLineLineIntersection _ -> pure (HalfSpaceSegmentSegmentIntersection seg)
