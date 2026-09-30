{-# OPTIONS_GHC -fplugin GHC.TypeLits.KnownNat.Solver #-}

module Flex.Geometry.Hyperplane
  ( Hyperplane (Hyperplane, equation)
  , evalHyperplane
  , sideTest
  , compareInDirection
  , hyperplanePointNormal
  , hyperplane2
  , hyperplane3
  ) where

import Flex.Geometry.Point
import Flex.Math
import Flex.Math.LieBracket

import Data.Bool
import Data.Enum (Enum (..))
import Data.Function (flip)
import GHC.Records (HasField (getField))
import GHC.TypeNats (type (+))
import Text.Show

newtype Hyperplane n x = Hyperplane {equation :: V (n + 1) x}
  deriving (Show)

instance (KnownNat n, AdditiveGroup x) => HasField "normal" (Hyperplane n x) (V n x) where
  getField :: Hyperplane n x -> V n x
  getField hy = negative (vn @n \i -> hy.equation ! succ i)

evalHyperplane ::
  forall n x.
  (KnownNat n, Ring x, Conjugate x) => Hyperplane n x -> Point n x -> x
evalHyperplane hy (Point p) = (.unScalar) do
  hy.equation <•> vn @(n + 1) \case
    0 -> one
    i -> p ! pred i

sideTest ::
  forall n x.
  (KnownNat n, Ord x, Ring x, Conjugate x) =>
  Point n x -> Hyperplane n x -> Ordering
sideTest = (compare zero .) . flip evalHyperplane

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
