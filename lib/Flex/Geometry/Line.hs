module Flex.Geometry.Line
  ( sameDirection
  , parallelV
  , largestInDirection
  , Line (through, direction)
  , linePoints
  , linePointVector
  , lineAt
  , parallel
  , Ray (line)
  , rayPointVector
  , rayAt
  , Segment (interval)
  , segment
  , start
  , midpoint
  , end
  , endpoints
  , segmentAt
  ) where

import Flex.Geometry.Hyperplane (compareInDirection)
import Flex.Geometry.Point
import Flex.Math
import Flex.Math.Category (type (~>) (OrdArrow))

import Data.Bool
import Data.Functor qualified as Data
import Data.Interval
import Data.Kind (Type)
import Data.Maybe
import GHC.Err (error)
import GHC.Records
import Text.Show (Show)

sameDirection ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) => V n x -> V n x -> Bool
sameDirection u v =
  let dot = u <•> v
      quad = quadrance u * quadrance v
   in quad == zero || (quad == dot * dot && sign dot == Positive)

parallelV ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) => V n x -> V n x -> Bool
parallelV u v = sameDirection u v || sameDirection u (negative v)

largestInDirection ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) =>
  V n x -> Point n x -> Point n x -> Point n x
largestInDirection dir u v = case compareInDirection dir u v of
  LT -> u
  EQ -> max u v
  GT -> v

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

parallel ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) =>
  Line n x -> Line n x -> Bool
parallel line0 line1 = parallelV line0.direction line1.direction

type Ray :: Natural -> Type -> Type
newtype Ray n x = Ray {line :: Line n x}
  deriving (Eq, Ord, Show, Data.Functor)

instance Morphisms (->) (->) (Ray n) where
  morphism :: (x -> y) -> Ray n x -> Ray n y
  morphism = Data.fmap

rayPointVector ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> V n x -> Maybe (Ray n x)
rayPointVector p v = morphism Ray (linePointVector p v)

rayAt ::
  (Absolute x x, Addition x x x, Multiplication x x x) =>
  Ray n x -> x -> Point n x
rayAt (Ray line) x = lineAt line (absolute x)

instance
  (Absolute x x, Addition x x x, Multiplication x x x) =>
  HasField "at" (Ray n x) (x -> Point n x)
  where
  getField :: Ray n x -> x -> Point n x
  getField = rayAt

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

instance
  (KnownNat n, Ord x, AdditiveGroup x) =>
  HasField "line" (Segment n x) (Line n x)
  where
  getField :: Segment n x -> Line n x
  getField s = Line s.start (s.end - s.start).v

start :: (KnownNat n, Ord x) => Segment n x -> Point n x
start (Segment (x :--: _)) = x
start _ = error "infinite start/end in start"

midpoint :: (KnownNat n, Ord x, Field x) => Segment n x -> Point n x
midpoint (Segment (x :--: y)) = lerp (one / (one + one)) x y
midpoint _ = error "infinite start/end in midpoint"

end :: (KnownNat n, Ord x) => Segment n x -> Point n x
end (Segment (_ :--: x)) = x
end _ = error "infinite start/end in end"

endpoints :: (KnownNat n, Ord x) => Segment n x -> [Point n x]
endpoints (Segment (x :--: y)) = [x, y]
endpoints _ = error "infinite start/end in endpoints"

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
