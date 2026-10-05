{-# LANGUAGE RecordWildCards #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

{- HLINT ignore "Redundant bracket" -}

module Flex.Geometry.Plane
  ( Plane (through, direction0, direction1)
  , planePoints
  , planePointVV
  , planeAt
  , planeNormal
  , planeEquation
  )
where

import Flex.Geometry.Line
import Flex.Geometry.Point
import Flex.Math
import Flex.Math.LieBracket

import Data.Functor qualified as Data
import Data.Kind (Type)
import Data.List qualified as List
import Data.Maybe
import GHC.Err (error)
import GHC.Records
import Text.Show (Show)

type Plane :: Natural -> Type -> Type
data Plane n x
  = Plane
  { through :: !(Point n x)
  , direction0 :: !(V n x)
  , direction1 :: !(V n x)
  }
  deriving (Eq, Ord, Show, Data.Functor)

instance Morphisms (->) (->) (Plane n) where
  morphism :: (x -> y) -> Plane n x -> Plane n y
  morphism = Data.fmap
  {-# INLINE morphism #-}

planePoints ::
  forall n x.
  (KnownNat n, Eq x, Absolute x x, Field x, Conjugate x) =>
  Point n x -> Point n x -> Point n x -> Maybe (Plane n x)
planePoints p q r = planePointVV p (q -. p) (r -. p)
{-# INLINE planePoints #-}

planePointVV ::
  forall n x.
  (KnownNat n, Eq x, Absolute x x, Field x, Conjugate x) =>
  Point n x -> V n x -> V n x -> Maybe (Plane n x)
planePointVV through direction0 direction1 = do
  guard do
    zero
      `List.notElem` morphism
        (morphism @_ @_ @(->) @(->) (absolute @x @x))
        (orthogonalize [direction0, direction1])
  pure Plane{..}
{-# INLINE planePointVV #-}

planeAt ::
  (Addition x x x, Multiplication x x x) =>
  Plane n x -> x -> x -> Point n x
planeAt plane lambda mu =
  plane.through
    + Point (lambda *. plane.direction0)
    + Point (mu *. plane.direction1)
{-# INLINE planeAt #-}

instance
  (Addition x x x, Multiplication x x x) =>
  HasField "at" (Plane n x) (x -> x -> Point n x)
  where
  getField :: Plane n x -> x -> x -> Point n x
  getField = planeAt
  {-# INLINE getField #-}

instance (KnownNat n, Eq x, AdditiveGroup x) => HasField "line0" (Plane n x) (Line n x) where
  getField :: Plane n x -> Line n x
  getField plane = case linePointV plane.through plane.direction0 of
    Nothing -> error "Plane.line0: zero"
    Just line0 -> line0
  {-# INLINE getField #-}

instance (KnownNat n, Eq x, AdditiveGroup x) => HasField "line1" (Plane n x) (Line n x) where
  getField :: Plane n x -> Line n x
  getField plane = case linePointV plane.through plane.direction1 of
    Nothing -> error "Plane.line1: zero"
    Just line1 -> line1
  {-# INLINE getField #-}

planeNormal :: (Eq x, Ring x) => Plane 3 x -> Line 3 x
planeNormal plane = case linePointV plane.through (plane.direction0 >< plane.direction1) of
  Nothing -> error "Plane.planeNormal: zero"
  Just line -> line
{-# INLINE planeNormal #-}

instance (Eq x, Ring x) => HasField "normal" (Plane 3 x) (Line 3 x) where
  getField :: (Eq x, Ring x) => Plane 3 x -> Line 3 x
  getField = planeNormal
  {-# INLINE getField #-}

planeEquation :: (Eq x, Ring x) => Plane 3 x -> V 4 x
planeEquation plane =
  let line = plane.normal
   in V4
        (line.v ! 0)
        (line.v ! 1)
        (line.v ! 2)
        ( line.v ! 0 * plane.through.v ! 0
            + line.v ! 1 * plane.through.v ! 1
            + line.v ! 2 * plane.through.v ! 2
        )
{-# INLINE planeEquation #-}
