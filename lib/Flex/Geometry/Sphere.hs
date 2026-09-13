module Flex.Geometry.Sphere where

import Flex.Geometry.Point
import Flex.Math.Category
import Flex.Math.Module
import Flex.Math.Numbers

import Data.Bool
import Data.Eq
import Data.Foldable qualified as Data
import Data.Functor qualified as Data
import Data.Ord
import Data.Traversable qualified as Data
import GHC.TypeNats (KnownNat)
import Text.Show (Show)

data Sphere n x = Sphere
  { centre :: !(Point n x)
  , radius :: !x
  }
  deriving
    ( Eq
    , Ord
    , Show
    , Data.Functor
    , Data.Foldable
    , Data.Traversable
    )

instance Morphisms (->) (->) (Sphere n) where
  morphism :: (x -> y) -> Sphere n x -> Sphere n y
  morphism = Data.fmap
instance (KnownNat n) => Folds (->) (->) (Sphere n) where
  foldWith :: (Monoid z) => (x -> z) -> Sphere n x -> z
  foldWith = Data.foldMap
instance (KnownNat n) => Traversals (->) (->) (Sphere n) where
  traverse :: (Applicative g) => (x -> g y) -> Sphere n x -> g (Sphere n y)
  traverse x_gy s = liftA2 Sphere (traverse x_gy s.centre) (x_gy s.radius)

instance
  (KnownNat n, Eq x, Root x, Conjugate x) =>
  PointUpon (Sphere n x) n x
  where
  pointUpon :: Point n x -> Sphere n x -> Bool
  pointUpon p sphere =
    2 √ (p.v <•> sphere.centre.v).unScalar == sphere.radius

newtype Ball n x = Ball {sphere :: Sphere n x}
  deriving
    ( Eq
    , Ord
    , Show
    , Data.Functor
    , Data.Foldable
    , Data.Traversable
    )

instance Morphisms (->) (->) (Ball n) where
  morphism :: (x -> y) -> Ball n x -> Ball n y
  morphism = Data.fmap
instance (KnownNat n) => Folds (->) (->) (Ball n) where
  foldWith :: (Monoid z) => (x -> z) -> Ball n x -> z
  foldWith = Data.foldMap
instance (KnownNat n) => Traversals (->) (->) (Ball n) where
  traverse :: (Applicative g) => (x -> g y) -> Ball n x -> g (Ball n y)
  traverse x_gy (Ball s) = morphism Ball (traverse x_gy s)

instance
  (KnownNat n, Ord x, Root x, Conjugate x) =>
  PointUpon (Ball n x) n x
  where
  pointUpon :: Point n x -> Ball n x -> Bool
  pointUpon p (Ball sphere) =
    2 √ (p.v <•> sphere.centre.v).unScalar <= sphere.radius
