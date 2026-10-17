{-# LANGUAGE UndecidableInstances #-}

module Flex.Geometry.Components where

import Flex.Math
import Flex.Math.Category
import Flex.Math.Optics

import Data.Type.Equality (type (~))
import GHC.TypeNats

class (Indices xs, Indices xs', Index xs ~ Index xs') => Components xs xs' where
  components :: IxTraversal1 (Index xs) xs xs' (Value xs) (Value xs')

instance (KnownNat n, 1 <= n, 1 + (n - 1) ~ n) => Components (V n x) (V n y) where
  components :: IxTraversal1 Natural (V n x) (V n y) x y
  components = conjoined traverse1 (itraverse1 @Natural . ixed)
instance Components (List1 x) (List1 y) where
  components :: IxTraversal1 Natural (List1 x) (List1 y) x y
  components = conjoined traverse1 (itraverse1 @Natural . ixed)
