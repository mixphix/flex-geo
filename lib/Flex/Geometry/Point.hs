{-# LANGUAGE UndecidableInstances #-}

module Flex.Geometry.Point
  ( Point (Point, v)
  , pointlike
  , Scalar (..)
  , lerp
  )
where

import Flex.Math
import Flex.Math.Category
import Flex.Math.Optics
import Flex.Math.Vector (setV)

import Data.Finite (Finite)
import Data.Foldable qualified as Data
import Data.Functor qualified as Data
import Data.Kind (Type)
import Data.Traversable qualified as Data
import Data.Type.Equality (type (~))
import Data.Type.Ord
import GHC.Records (HasField (getField))
import GHC.TypeNats
import Text.Show (Show)

type Point :: Natural -> Type -> Type
newtype Point n x = Point {v :: V n x}
  deriving
    ( Eq
    , Ord
    , Show
    , Data.Functor
    , Data.Foldable
    , Data.Traversable
    )

pointlike :: (V n x -> V m y) -> Point n x -> Point m y
pointlike onV (Point v) = Point (onV v)
{-# INLINE pointlike #-}

instance Morphisms (->) (->) (Point n) where
  morphism :: (x -> y) -> Point n x -> Point n y
  morphism = Data.fmap
  {-# INLINE morphism #-}
instance (KnownNat n) => Folds (->) (->) (Point n) where
  foldWith :: (Monoid z) => (x -> z) -> Point n x -> z
  foldWith x_z (Point v) = foldWith x_z v
  {-# INLINE foldWith #-}
instance (KnownNat n) => Traversals (->) (->) (Point n) where
  traverse :: (Applicative g) => (x -> g y) -> Point n x -> g (Point n y)
  traverse x_gy (Point v) = morphism Point (traverse x_gy v)
  {-# INLINE traverse #-}
instance (KnownNat n, 1 <= n, 1 + (n - 1) ~ n) => Folds1 (->) (->) (Point n) where
  foldWith1 :: (Semigroup z) => (x -> z) -> Point n x -> z
  foldWith1 x_z (Point v) = foldWith1 x_z v
  {-# INLINE foldWith1 #-}
instance (KnownNat n, 1 <= n, 1 + (n - 1) ~ n) => Traversals1 (->) (->) (Point n) where
  traverse1 :: (Apply g) => (x -> g y) -> Point n x -> g (Point n y)
  traverse1 x_gy (Point v) = morphism Point (traverse1 x_gy v)
  {-# INLINE traverse1 #-}

instance Morphisms (Ix Natural) (->) (Point n) where
  morphism :: Ix Natural x y -> Point n x -> Point n y
  morphism (Ix i_x_y) (Point v) = Point (morphism (Ix i_x_y) v)
  {-# INLINE morphism #-}
instance (KnownNat n) => Folds (Ix Natural) (->) (Point n) where
  foldWith :: (Monoid z) => Ix Natural x z -> Point n x -> z
  foldWith (Ix i_x_z) (Point v) = foldWith (Ix i_x_z) v
  {-# INLINE foldWith #-}
instance (KnownNat n) => Traversals (Ix Natural) (->) (Point n) where
  traverse :: (Applicative g) => Ix Natural x (g y) -> Point n x -> g (Point n y)
  traverse (Ix i_x_gy) (Point v) = morphism Point (traverse (Ix i_x_gy) v)
  {-# INLINE traverse #-}
instance (KnownNat n, 1 <= n, 1 + (n - 1) ~ n) => Folds1 (Ix Natural) (->) (Point n) where
  foldWith1 :: (Semigroup z) => Ix Natural x (z) -> Point n x -> z
  foldWith1 (Ix i_x_z) (Point v) = foldWith1 (Ix i_x_z) v
  {-# INLINE foldWith1 #-}
instance (KnownNat n, 1 <= n, 1 + (n - 1) ~ n) => Traversals1 (Ix Natural) (->) (Point n) where
  traverse1 :: (Apply g) => Ix Natural x (g y) -> Point n x -> g (Point n y)
  traverse1 (Ix i_x_gy) (Point v) = morphism Point (traverse1 (Ix i_x_gy) v)
  {-# INLINE traverse1 #-}

instance (KnownNat n) => Collectable (Point n) where
  collect :: (Along f) => (x -> Point n y) -> f x -> Point n (f y)
  collect x_dy fx = Point (collect ((.v) . x_dy) fx)
  {-# INLINE collect #-}
instance (KnownNat n) => Tabulation (Point n) where
  type Table (Point n) = Finite n
  fromTable :: (Finite n -> x) -> Point n x
  fromTable f = Point (fromTable f)
  {-# INLINE fromTable #-}
  toTable :: Point n x -> Finite n -> x
  toTable (Point v) = toTable v
  {-# INLINE toTable #-}

instance Each (Point n x) (Point n y) x y where
  each :: Traversal (Point n x) (Point n y) x y
  each x_fy (Point v) = morphism Point (each x_fy v)
  {-# INLINE each #-}
instance Indices (Point n x) where
  type Index (Point n x) = Natural
  type Value (Point n x) = x
  index :: Natural -> Traversal' (Point n x) x
  index i = lens (\(Point v) -> v ! i) (\(Point v) x -> Point (setV i x v))
  {-# INLINE index #-}

instance (KnownNat n, n > 0) => HasField "x" (Point n x) x where
  getField :: Point n x -> x
  getField (Point v) = v ! 0
  {-# INLINE getField #-}
instance (KnownNat n, n > 1) => HasField "y" (Point n x) x where
  getField :: Point n x -> x
  getField (Point v) = v ! 1
  {-# INLINE getField #-}
instance (KnownNat n, n > 2) => HasField "z" (Point n x) x where
  getField :: Point n x -> x
  getField (Point v) = v ! 2
  {-# INLINE getField #-}
instance (KnownNat n, n > 3) => HasField "w" (Point n x) x where
  getField :: Point n x -> x
  getField (Point v) = v ! 3
  {-# INLINE getField #-}

instance (Addition x x x) => Addition (Point n x) (V n x) (Point n x) where
  (+.) :: Point n x -> V n x -> Point n x
  Point p +. v = Point (p + v)
  {-# INLINE (+.) #-}
instance (Subtraction x x x) => Subtraction (Point n x) (Point n x) (V n x) where
  (-.) :: Point n x -> Point n x -> V n x
  Point p -. Point q = p - q
  {-# INLINE (-.) #-}

lerp :: (Ring x) => x -> Point n x -> Point n x -> Point n x
lerp k (Point u) (Point v) = Point (k *. u + (one - k) *. v)
{-# INLINE lerp #-}
