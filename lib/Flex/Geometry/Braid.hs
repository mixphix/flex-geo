{-# OPTIONS_GHC -fplugin GHC.TypeLits.KnownNat.Solver #-}

module Flex.Geometry.Braid where

import Flex.Math.Category
import Flex.Math.Function
import Flex.Math.Numbers
import Flex.Math.Permutation

import Data.Bool
import Data.Bounded (Bounded (..))
import Data.Char (Char)
import Data.Either
import Data.Enum (Enum (..))
import Data.Eq
import Data.Finite (Finite)
import Data.Function (fix, flip, on)
import Data.Kind (Type)
import Data.List qualified as List
import Data.Maybe
import Data.Proxy (Proxy (Proxy))
import Data.Type.Equality (type (:~:) (Refl), type (~))
import GHC.TypeNats
import Text.Show (Show (show))

type Cross :: Nat -> Type
data Cross n
  = Over !(Finite n)
  | Under !(Finite n)
  deriving (Eq, Show)

switch :: Cross n -> Cross n
switch = \case
  Over n -> Under n
  Under n -> Over n

crunchR2 :: [Cross n] -> [Cross n]
crunchR2 =
  let step = flip fix False \rec !changed -> \case
        Over i : Under j : rest | i == j -> rec True rest
        Under i : Over j : rest | i == j -> rec True rest
        x : xs -> morphism (x :) (rec changed xs)
        xs -> if changed then Just xs else Nothing
   in flip loop \xs -> maybe (Right xs) Left (step xs)

crunchR3 :: forall n. (KnownNat n) => [Cross n] -> [Cross n]
crunchR3 =
  let step = flip fix False \rec !changed -> \case
        Over i : Over j : Under k : rest
          | i == k && i /= maxBound && succ i == j -> morphism
              do (Under j :) . (Over i :) . (Over j :)
              do rec True rest
        x : xs -> morphism (x :) (rec changed xs)
        xs -> if changed then Just xs else Nothing
   in flip loop \xs -> maybe (Right xs) Left (step xs)

crunch :: (KnownNat n) => [Cross n] -> [Cross n]
crunch = crunchR2 . crunchR3 . crunchR2

type Braid :: Nat -> Type
newtype Braid n = Braid {braid :: [Cross n]}
  deriving (Show)

instance (KnownNat n) => Eq (Braid n) where
  (==) :: Braid n -> Braid n -> Bool
  Braid b == Braid b' = crunch b == crunch b'

instance (KnownNat n) => Addition (Braid n) (Braid n) (Braid n) where
  (+.) :: Braid n -> Braid n -> Braid n
  Braid b +. Braid b' = Braid (crunch (b <> b'))
instance (KnownNat n) => Additive (Braid n) where
  zero :: Braid n
  zero = Braid []
instance (KnownNat n) => Subtraction (Braid n) (Braid n) (Braid n) where
  (-.) :: Braid n -> Braid n -> Braid n
  b -. b' = b + negative b'
instance (KnownNat n) => AdditiveGroup (Braid n) where
  negative :: Braid n -> Braid n
  negative (Braid b) = Braid (morphism switch (List.reverse b))

mirror :: Braid n -> Braid n
mirror (Braid xs) = Braid do
  flip fix xs \rec -> \case
    [] -> []
    Over i : rest -> Under i : rec rest
    Under i : rest -> Over i : rec rest

permutation :: (KnownNat n) => Braid n -> S n
permutation (Braid xs) = flip foldWith xs \case
  Over i -> transposition i
  Under i -> transposition i

data Tangle m n where
  T0 :: Tangle 1 1
  TP :: Tangle 2 2
  TN :: Tangle 2 2
  TT :: Tangle 2 0
  TB :: Tangle 0 2
  TV ::
    (KnownNat m, KnownNat n, KnownNat p) =>
    Tangle m n -> Tangle n p -> Tangle m p
  TH ::
    ( KnownNat m
    , KnownNat n
    , KnownNat o
    , KnownNat p
    , mo ~ m + o
    , np ~ n + p
    ) =>
    Tangle m n -> Tangle o p -> Tangle mo np
instance Show (Tangle m n) where
  show :: Tangle m n -> [Char]
  show = \case
    T0 -> "T0"
    TP -> "TP"
    TN -> "TN"
    TT -> "TT"
    TB -> "TB"
    TV t t' -> "TV (" <> show t <> ") (" <> show t' <> ")"
    TH t t' -> "TH (" <> show t <> ") (" <> show t' <> ")"

(===) ::
  forall m n. (KnownNat m, KnownNat n) => Tangle m n -> Tangle m n -> Bool
(===) = \cases
  T0 T0 -> True
  TP TP -> True
  TN TN -> True
  TP TN -> False
  TT TT -> True
  TB TB -> True
  (TV (s0 :: Tangle m n0) (s1 :: Tangle n0 p0))
    (TV (t0 :: Tangle m n1) (t1 :: Tangle n1 p1)) -> case decideNat (Proxy @n0) (Proxy @n1) of
      Left _ -> False
      Right Refl -> case decideNat (Proxy @p0) (Proxy @p1) of
        Left _ -> False
        Right Refl -> s0 === t0 && s1 === t1
  (TH (s0 :: Tangle m0 n0) (s1 :: Tangle o0 p0) :: Tangle m n)
    (TH (t0 :: Tangle m1 n1) (t1 :: Tangle o1 p1) :: Tangle m n) ->
      case decideNat (Proxy @o0) (Proxy @o1) of
        Left _ -> False
        Right Refl -> case decideNat (Proxy @p0) (Proxy @p1) of
          Left _ -> False
          Right Refl -> case decideNat (Proxy @n0) (Proxy @n1) of
            Left _ -> False
            Right Refl -> s0 === t0 && s1 === t1
  _ _ -> False

simplify :: Tangle m n -> Tangle m n
simplify = \case
  T0 -> T0
  TP -> TP
  TN -> TN
  TT -> TT
  TB -> TB
  TV T0 T0 -> T0
  -- reidemeister 2
  TV TP TN -> TH T0 T0
  TV TN TP -> TH T0 T0
  --
  TV (TV a b) c -> TV a (TV b c)
  TV TB (TV TP TT) -> TV TB TT
  TV TB (TV TN TT) -> TV TB TT
  TV (TH T0 T0) a -> a
  TV a (TH T0 T0) -> a
  TV a (TV TP TN) -> a
  TV a (TV TN TP) -> a
  -- yang-baxter (reidemeister 3)
  TV (TH TP T0) (TV (TH TP T0) (TH TP T0)) ->
    TV (TH T0 TP) (TV (TH TP T0) (TH T0 TP))
  TV (TH TN T0) (TV (TH TN T0) (TH TN T0)) ->
    TV (TH T0 TN) (TV (TH TN T0) (TH T0 TN))
  -- reidemeister 1
  TV (TH T0 TB) (TV (TH TP T0) (TH T0 TT)) -> T0
  TV (TH T0 TB) (TV (TH TN T0) (TH T0 TT)) -> T0
  TV (TH TB T0) (TV (TH T0 TP) (TH TT T0)) -> T0
  TV (TH TB T0) (TV (TH T0 TN) (TH TT T0)) -> T0
  --
  TV mn np -> TV (simplify mn) (simplify np)
  TH mn op -> TH (simplify mn) (simplify op)

squish :: (KnownNat m, KnownNat n) => Tangle m n -> Tangle m n
squish t
  | t === t' = t'
  | otherwise = squish t'
 where
  t' = simplify t

instance (KnownNat m, KnownNat n) => Eq (Tangle m n) where
  (==) :: Tangle m n -> Tangle m n -> Bool
  (==) = on (===) squish
