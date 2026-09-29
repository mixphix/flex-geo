{-# LANGUAGE UndecidableInstances #-}

module Flex.Geometry.Line
  ( sameDirection
  , largestInDirection
  , Line (through, direction)
  , linePoints
  , linePointVector
  , lineAt
  , HalfLine (line)
  , halfLinePointVector
  , halfLineAt
  , Segment (interval)
  , segment
  , segmentCO
  , start
  , end
  , segmentAt
  ) where

import Flex.Geometry.Point
import Flex.Math
import Flex.Math.Category (type (~>) (OrdArrow))

import Data.Bool
import Data.Functor qualified as Data
import Data.Interval
import Data.Kind (Type)
import Data.List qualified as List
import Data.Maybe
import Data.Tuple
import GHC.Err (error)
import GHC.Records
import Text.Show (Show)

firstNonzero :: (Eq x, Additive x) => V n x -> x
firstNonzero = foldl (\nz v -> if nz == zero then v else nz) zero

allNonzeroSame :: (Eq x, Additive x) => V n x -> (Bool, x)
allNonzeroSame v =
  foldl
    (\(b, z) l -> (b && l `List.elem` [z, zero], if z == zero then l else z))
    (True, firstNonzero v)
    v

sameDirection ::
  (KnownNat n, Eq x, Additive x, Division x x x, Signed x) =>
  V n x -> V n x -> Bool
sameDirection u v =
  let lambda = liftA2 (\u_ v_ -> if u_ == zero && v_ == zero then zero else u_ / v_) u v
   in lambda /= zero
        && fst (allNonzeroSame lambda)
        && all ((/= Negative) . sign) lambda

largestInDirection ::
  (KnownNat n, Eq x, AdditiveGroup x, Division x x x, Signed x) =>
  V n x -> V n x -> V n x -> Maybe (V n x)
largestInDirection dir u v
  | sameDirection dir u && sameDirection dir v =
      let lambdaU = liftA2 (\u_ d_ -> if d_ == zero && u_ == zero then zero else u_ / d_) u dir
          lambdaV = liftA2 (\v_ d_ -> if d_ == zero && v_ == zero then zero else v_ / d_) v dir
          lu = snd (allNonzeroSame lambdaU)
          lv = snd (allNonzeroSame lambdaV)
       in if max lu lv == lu then Just u else Just v
  | sameDirection (negative dir) u && sameDirection dir v = Just v
  | sameDirection (negative dir) v && sameDirection dir u = Just u
  | otherwise = Nothing

type Line :: Natural -> Type -> Type
data Line n x
  = Line
  { through :: !(Point n x)
  , direction :: !(V n x)
  }
  deriving (Eq, Ord, Show, Data.Functor)

instance Morphisms (->) (->) (Line n) where
  morphism :: (x -> y) -> Line n x -> Line n y
  morphism = Data.fmap

linePoints ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> Point n x -> Maybe (Line n x)
linePoints thru@(Point a) (Point b) = do
  guard (a /= b)
  Just (Line thru (b - a))

linePointVector ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> V n x -> Maybe (Line n x)
linePointVector p v = do
  guard (v /= zero)
  Just (Line p v)

lineAt ::
  (Addition x x x, Multiplication x x x) =>
  Line n x -> x -> Point n x
lineAt line t = line.through + Point (t *. line.direction)

instance
  (Addition x x x, Multiplication x x x) =>
  HasField "at" (Line n x) (x -> Point n x)
  where
  getField :: Line n x -> x -> Point n x
  getField = lineAt

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  PointUpon (Line n x) n x
  where
  pointUpon :: Point n x -> Line n x -> Bool
  pointUpon a line =
    a == line.through || zero `List.elem` orthogonalize [line.through -. a, line.direction]

type HalfLine :: Natural -> Type -> Type
newtype HalfLine n x = HalfLine {line :: Line n x}
  deriving (Eq, Ord, Show, Data.Functor)

instance Morphisms (->) (->) (HalfLine n) where
  morphism :: (x -> y) -> HalfLine n x -> HalfLine n y
  morphism = Data.fmap

halfLinePointVector ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> V n x -> Maybe (HalfLine n x)
halfLinePointVector p v = morphism HalfLine (linePointVector p v)

halfLineAt ::
  (Absolute x x, Addition x x x, Multiplication x x x) =>
  HalfLine n x -> x -> Point n x
halfLineAt (HalfLine line) x = lineAt line (absolute x)

instance
  (Absolute x x, Addition x x x, Multiplication x x x) =>
  HasField "at" (HalfLine n x) (x -> Point n x)
  where
  getField :: HalfLine n x -> x -> Point n x
  getField = halfLineAt

instance
  (KnownNat n, Eq x, Field x, Conjugate x, Signed x) =>
  PointUpon (HalfLine n x) n x
  where
  pointUpon :: Point n x -> HalfLine n x -> Bool
  pointUpon a halfline =
    a == halfline.line.through || do
      pointUpon a halfline.line
        && sameDirection (a -. halfline.line.through) halfline.line.direction

type Segment :: Natural -> Type -> Type
newtype Segment n x = Segment {interval :: Interval (Point n x)}
  deriving (Eq, Ord, Show)

instance (KnownNat n) => Morphisms (~>) (->) (Segment n) where
  morphism :: (x ~> y) -> Segment n x -> Segment n y
  morphism (OrdArrow x_y) (Segment i) = Segment (morphism (OrdArrow (morphism x_y)) i)

segment :: (KnownNat n, Ord x) => Point n x -> Point n x -> Maybe (Segment n x)
segment p q
  | p /= q = Just (Segment (p :||: q))
  | otherwise = Nothing

segmentCO :: (KnownNat n, Ord x) => Point n x -> Point n x -> Maybe (Segment n x)
segmentCO p q
  | p /= q = Just (Segment (p :|>: q))
  | otherwise = Nothing

instance
  (KnownNat n, Ord x, AdditiveGroup x) =>
  HasField "line" (Segment n x) (Line n x)
  where
  getField :: Segment n x -> Line n x
  getField s = Line s.start (s.end - s.start).v

start :: (KnownNat n, Ord x) => Segment n x -> Point n x
start (Segment (x :--: _)) = x
start _ = error "infinite start/end in start"

end :: (KnownNat n, Ord x) => Segment n x -> Point n x
end (Segment (_ :--: x)) = x
end _ = error "infinite start/end in end"

segmentAt ::
  (KnownNat n, Ord x, AdditiveGroup x, Multiplicative x) =>
  Segment n x -> x -> Maybe (Point n x)
segmentAt (Segment (s :--: e)) x = do
  guard (Meridian x `within` (zero :||: one))
  line <- linePoints s e
  Just (line.at x)
segmentAt _ _ = Nothing

instance (KnownNat n, Ord x) => HasField "start" (Segment n x) (Point n x) where
  getField :: Segment n x -> Point n x
  getField = start
instance (KnownNat n, Ord x) => HasField "end" (Segment n x) (Point n x) where
  getField :: Segment n x -> Point n x
  getField = end
instance
  (KnownNat n, Ord x, AdditiveGroup x, Multiplicative x) =>
  HasField "atMaybe" (Segment n x) (x -> Maybe (Point n x))
  where
  getField :: Segment n x -> x -> Maybe (Point n x)
  getField = segmentAt
instance
  (KnownNat n, Ord x, AdditiveGroup x, Multiplicative x) =>
  HasField "at" (Segment n x) (x -> Point n x)
  where
  getField :: Segment n x -> x -> Point n x
  getField = (fromMaybe (error "Segment.at: off") .) . segmentAt

instance
  (KnownNat n, Ord x, Field x, Conjugate x) =>
  PointUpon (Segment n x) n x
  where
  pointUpon :: Point n x -> Segment n x -> Bool
  pointUpon a s = pointUpon a s.line && Meridian a `within` s.interval
