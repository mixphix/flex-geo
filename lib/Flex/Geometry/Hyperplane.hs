{-# OPTIONS_GHC -fplugin GHC.TypeLits.KnownNat.Solver #-}

module Flex.Geometry.Hyperplane
  ( Hyperplane (Hyperplane, equation)
  , hyperplaneAt
  , sideTest
  , compareInDirection
  , hyperplanePointNormal
  , pointOnHyperplane
  , hyperplane2
  , hyperplane3
  ) where

import Flex.Geometry.Point
import Flex.Math
import Flex.Math.LieBracket
import Flex.Math.Optics
import Flex.Math.Vector

import Data.Bool
import Data.Enum (Enum (..))
import Data.Function (flip, (&))
import Data.Type.Equality (type (~))
import Data.Type.Ord
import GHC.Err (error)
import GHC.Records (HasField (getField))
import GHC.TypeNats (type (+))
import Text.Show

newtype Hyperplane n x = Hyperplane {equation :: V (n + 1) x}
  deriving (Eq, Ord, Show)

instance Morphisms (->) (->) (Hyperplane n) where
  morphism :: (x -> y) -> Hyperplane n x -> Hyperplane n y
  morphism x_y (Hyperplane equation) = Hyperplane (morphism x_y equation)
instance Folds (->) (->) (Hyperplane n) where
  foldWith :: (Monoid z) => (x -> z) -> Hyperplane n x -> z
  foldWith x_z (Hyperplane equation) = foldWith x_z equation
instance Traversals (->) (->) (Hyperplane n) where
  traverse ::
    (Applicative f) =>
    (x -> f y) -> Hyperplane n x -> f (Hyperplane n y)
  traverse x_fy (Hyperplane equation) =
    morphism Hyperplane (traverse x_fy equation)

instance (KnownNat n, AdditiveGroup x) => HasField "normal" (Hyperplane n x) (V n x) where
  getField :: Hyperplane n x -> V n x
  getField hy = negative (vn @n \i -> hy.equation ! succ i)

hyperplaneAt ::
  forall n x.
  (KnownNat n, Ring x, Conjugate x) => Hyperplane n x -> Point n x -> x
hyperplaneAt hy (Point p) = (.unScalar) do
  hy.equation <•> vn @(n + 1) \case
    0 -> one
    i -> p ! pred i

instance
  (KnownNat n, Ring x, Conjugate x) =>
  HasField "at" (Hyperplane n x) (Point n x -> x)
  where
  getField :: Hyperplane n x -> Point n x -> x
  getField = hyperplaneAt

sideTest ::
  forall n x.
  (KnownNat n, Ord x, Ring x, Conjugate x) =>
  Point n x -> Hyperplane n x -> Ordering
sideTest = (flip compare zero .) . flip hyperplaneAt

compareInDirection ::
  forall n x.
  (KnownNat n, Ord x, Ring x, Conjugate x) =>
  V n x -> Point n x -> Point n x -> Ordering
compareInDirection v p q = sideTest p (hyperplanePointNormal q v)

hyperplanePointNormal ::
  forall n x.
  (KnownNat n, Ring x, Conjugate x) => Point n x -> V n x -> Hyperplane n x
hyperplanePointNormal (Point p) n = Hyperplane do
  vn @(n + 1) \case
    0 -> (p <•> n).unScalar
    i -> negative (n ! pred i)

pointOnHyperplane ::
  (KnownNat n, n >= 1, (n + 1) ~ (1 + n), Eq x, Field x, Conjugate x) =>
  Hyperplane n x -> Point n x
pointOnHyperplane hy = case uncons hy.equation of
  (a0, a)
    | a0 == zero -> Point zero
    | otherwise -> case ifoldWith (\i ai -> [(i, ai) | ai /= zero]) a of
        [] -> error "Flex.Geometry.Hyperplane.pointOnHyperplane: zero"
        (i, ai) : _ -> Point zero & index i .~ (negative a0 / ai)

hyperplane2 :: (Eq x, Ring x) => Point 2 x -> Point 2 x -> Hyperplane 2 x
hyperplane2 p q
  | p.x /= q.x =
      let a = q.y - p.y
          b = p.x - q.x
          c = (q.x - p.x) * p.y - (q.y - p.y) * p.x
       in Hyperplane (V3 c a b)
  | otherwise = Hyperplane (V3 p.x (negative one) zero)

hyperplane3 ::
  (Eq x, Ring x, Conjugate x) =>
  Point 3 x -> Point 3 x -> Point 3 x -> Hyperplane 3 x
hyperplane3 p q r =
  let u = q -. p
      v = r -. p
   in hyperplanePointNormal p (u >< v)
