module Flex.Geometry.Project where

import Flex.Geometry.Line
import Flex.Math
import Flex.Math.Category

import Data.Bool
import Data.Foldable qualified as Data
import Data.Functor qualified as Data
import Data.Traversable qualified as Data
import Text.Show (Show)

newtype Project n x = Project {v :: Projective (V n x)}
  deriving (Show, Data.Functor, Data.Foldable, Data.Traversable)
instance (KnownNat n, Ring x, Conjugate x, Signed x) => Eq (Project n x) where
  (==) :: Project n x -> Project n x -> Bool
  Project u == Project v =
    (u /= zero && v /= zero) --> case (u, v) of
      (Projective u_, Projective v_) -> dependent u_ v_
      (Infinity, Projective _) -> False
      (Projective _, Infinity) -> False
      (Infinity, Infinity) -> True

instance Morphisms (->) (->) (Project n) where
  morphism :: (x -> y) -> Project n x -> Project n y
  morphism = Data.fmap
  {-# INLINE morphism #-}
instance (KnownNat n) => Folds (->) (->) (Project n) where
  foldWith :: (Monoid z) => (x -> z) -> Project n x -> z
  foldWith x_z (Project v) = foldWith (foldWith @_ @(->) x_z) v
  {-# INLINE foldWith #-}
instance (KnownNat n) => Traversals (->) (->) (Project n) where
  traverse :: (Applicative g) => (x -> g y) -> Project n x -> g (Project n y)
  traverse x_gy (Project v) = morphism Project (traverse (traverse @_ @(->) x_gy) v)
  {-# INLINE traverse #-}

instance Morphisms (Ix Natural) (->) (Project n) where
  morphism :: Ix Natural x y -> Project n x -> Project n y
  morphism (Ix i_x_y) (Project v) = Project (morphism (morphism @_ @_ @_ @(->) (Ix i_x_y)) v)
  {-# INLINE morphism #-}
instance (KnownNat n) => Folds (Ix Natural) (->) (Project n) where
  foldWith :: (Monoid z) => Ix Natural x z -> Project n x -> z
  foldWith (Ix i_x_z) (Project v) = foldWith (foldWith @_ @(->) (Ix i_x_z)) v
  {-# INLINE foldWith #-}
instance (KnownNat n) => Traversals (Ix Natural) (->) (Project n) where
  traverse ::
    (Applicative g) => Ix Natural x (g y) -> Project n x -> g (Project n y)
  traverse (Ix i_x_gy) (Project v) = morphism Project (traverse (traverse @_ @(->) (Ix i_x_gy)) v)
  {-# INLINE traverse #-}
