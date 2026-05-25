module Flex.Geometry.Sphere where

import Flex.Geometry.Point
import Flex.Math.Module
import Flex.Math.Numbers

import Data.Bool
import Data.Eq
import Data.Foldable
import Data.Functor
import Data.Ord
import Data.Traversable (Traversable)
import GHC.TypeNats (KnownNat)
import Text.Show (Show)

data Sphere n x
  = Sphere
  { centre :: Point n x
  , radius :: x
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  PointUpon (Sphere n x) n x
  where
  pointUpon :: Point n x -> Sphere n x -> Bool
  pointUpon p sphere =
    2 √ (p <•> sphere.centre) == ScalarP sphere.radius

newtype Ball n x = Ball {surface :: Sphere n x}
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

instance
  (KnownNat n, Ord x, Root x, Conjugate x) =>
  PointUpon (Ball n x) n x
  where
  pointUpon :: Point n x -> Ball n x -> Bool
  pointUpon p (Ball sphere) =
    2 √ (p <•> sphere.centre) <= ScalarP sphere.radius
