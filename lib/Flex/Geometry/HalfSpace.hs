module Flex.Geometry.HalfSpace
  ( Direction (Upward, Downward)
  , HalfSpace (HalfSpace, direction, hyperplane)
  , otherHalfSpace
  , _direction
  , _hyperplane
  ) where

import Flex.Geometry.Hyperplane
import Flex.Math
import Flex.Math.Optics

import Text.Show (Show)

data Direction
  = Upward
  | Downward
  deriving (Eq, Ord, Show)

otherDirection :: Direction -> Direction
otherDirection = \case
  Upward -> Downward
  Downward -> Upward

data HalfSpace n x = HalfSpace
  { direction :: Direction
  , hyperplane :: Hyperplane n x
  }
  deriving (Eq, Ord, Show)

otherHalfSpace :: HalfSpace n x -> HalfSpace n x
otherHalfSpace (HalfSpace dir hy) = HalfSpace (otherDirection dir) hy

_direction :: Lens' (HalfSpace n x) Direction
_direction = lens (.direction) (\hs dir -> hs{direction = dir})

_hyperplane :: Lens' (HalfSpace n x) (Hyperplane n x)
_hyperplane = lens (.hyperplane) (\hs hy -> hs{hyperplane = hy})

instance Morphisms (->) (->) (HalfSpace n) where
  morphism :: (x -> y) -> HalfSpace n x -> HalfSpace n y
  morphism x_y (HalfSpace dir hy) = HalfSpace dir (morphism x_y hy)
instance Folds (->) (->) (HalfSpace n) where
  foldWith :: (Monoid z) => (x -> z) -> HalfSpace n x -> z
  foldWith x_z (HalfSpace _ hy) = foldWith x_z hy
instance Traversals (->) (->) (HalfSpace n) where
  traverse ::
    (Applicative f) =>
    (x -> f y) -> HalfSpace n x -> f (HalfSpace n y)
  traverse x_fy (HalfSpace dir hy) =
    morphism (HalfSpace dir) (traverse x_fy hy)
