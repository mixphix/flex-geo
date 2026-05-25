{-# LANGUAGE UndecidableInstances #-}

module Flex.Geometry.Line
  ( Line (through, direction)
  , linePoints
  , linePointVector
  , lineAt
  , HalfLine (line)
  , halfLinePointVector
  , halfLineAt
  , Segment (interval)
  , segment
  , start
  , end
  , segmentAt
  ) where

import Flex.Geometry.Point
import Flex.Math.Category
import Flex.Math.Matrix
import Flex.Math.Numbers
import Flex.Math.Suspension

import Data.Bool
import Data.Eq (Eq (..))
import Data.Foldable
import Data.Functor qualified as Data
import Data.Interval
import Data.Kind (Type)
import Data.Maybe
import Data.Ord (Ord)
import GHC.Err (error)
import GHC.Records
import GHC.TypeNats
import Text.Show (Show)

type Line :: Nat -> Type -> Type
data Line n x
  = Line
  { through :: Point n x
  , direction :: V n x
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
    let ta = line.through.v - a.v
        td = line.through.v - line.direction
     in a == line.through || zero `elem` orthogonalize [ta, td]

type HalfLine :: Nat -> Type -> Type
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

type Segment :: Nat -> Type -> Type
newtype Segment n x = Segment {interval :: Interval (Point n x)}
  deriving (Eq, Ord, Show)

instance (KnownNat n) => Morphisms (~>) (->) (Segment n) where
  morphism :: (x ~> y) -> Segment n x -> Segment n y
  morphism (OrdArrow x_y) (Segment i) = Segment (imap (OrdArrow (morphism x_y)) i)

segment :: (KnownNat n, Ord x) => Point n x -> Point n x -> Maybe (Segment n x)
segment p q
  | p /= q = Just (Segment (p :||: q))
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
