module Flex.Geometry.Sphere where

import Flex.Geometry.Point
import Flex.Math

import Data.Foldable qualified as Data
import Data.Functor qualified as Data
import Data.Traversable qualified as Data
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
instance Folds (->) (->) (Sphere n) where
  foldWith :: (Monoid z) => (x -> z) -> Sphere n x -> z
  foldWith = Data.foldMap
instance (KnownNat n) => Traversals (->) (->) (Sphere n) where
  traverse :: (Applicative g) => (x -> g y) -> Sphere n x -> g (Sphere n y)
  traverse x_gy s = liftA2 Sphere (traverse x_gy s.centre) (x_gy s.radius)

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
instance Folds (->) (->) (Ball n) where
  foldWith :: (Monoid z) => (x -> z) -> Ball n x -> z
  foldWith = Data.foldMap
instance (KnownNat n) => Traversals (->) (->) (Ball n) where
  traverse :: (Applicative g) => (x -> g y) -> Ball n x -> g (Ball n y)
  traverse x_gy (Ball s) = morphism Ball (traverse x_gy s)
