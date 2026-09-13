{-# LANGUAGE RecordWildCards #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

{- HLINT ignore "Redundant bracket" -}

module Flex.Geometry.Plane
  ( Plane (through, direction0, direction1)
  , planePoints
  , planePointVectors
  , planeAt
  , planeNormal
  , planeEquation
  ) where

import Flex.Geometry.Line
import Flex.Geometry.Point
import Flex.Math.Category
import Flex.Math.LieBracket
import Flex.Math.Matrix
import Flex.Math.Module
import Flex.Math.Numbers

import Data.Bool
import Data.Eq
import Data.Function
import Data.Functor qualified as Data
import Data.Kind (Type)
import Data.List qualified as List
import Data.Maybe
import Data.Ord
import GHC.Err (error)
import GHC.Records
import Text.Show (Show)

type Plane :: Nat -> Type -> Type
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

planePoints ::
  forall n x.
  (KnownNat n, Eq x, Absolute x x, Field x, Conjugate x) =>
  Point n x -> Point n x -> Point n x -> Maybe (Plane n x)
planePoints (Point p) (Point q) (Point r) = do
  let pq = q - p
      pr = r - p
  guard
    ( zero
        `List.notElem` morphism
          (morphism (absolute @x @x) :: V n x -> V n x)
          (orthogonalize [pq, pr])
    )
  Just (Plane (Point p) pq pr)

planePointVectors ::
  forall n x.
  (KnownNat n, Eq x, Absolute x x, Field x, Conjugate x) =>
  Point n x -> V n x -> V n x -> Maybe (Plane n x)
planePointVectors through direction0 direction1 = do
  guard
    ( zero
        `List.notElem` morphism
          (morphism (absolute @x @x) :: V n x -> V n x)
          (orthogonalize [direction0, direction1])
    )
  Just Plane{..}

planeAt ::
  (Addition x x x, Multiplication x x x) =>
  Plane n x -> x -> x -> Point n x
planeAt plane lambda mu =
  plane.through
    + Point (lambda *. plane.direction0)
    + Point (mu *. plane.direction1)

instance
  (Addition x x x, Multiplication x x x) =>
  HasField "at" (Plane n x) (x -> x -> Point n x)
  where
  getField :: Plane n x -> x -> x -> Point n x
  getField = planeAt
instance (KnownNat n, Eq x, AdditiveGroup x) => HasField "line0" (Plane n x) (Line n x) where
  getField :: Plane n x -> Line n x
  getField plane =
    fromMaybe (error "Plane.line0: zero") $
      linePointVector plane.through plane.direction0
instance (KnownNat n, Eq x, AdditiveGroup x) => HasField "line1" (Plane n x) (Line n x) where
  getField :: Plane n x -> Line n x
  getField plane =
    fromMaybe (error "Plane.line1: zero") $
      linePointVector plane.through plane.direction1

planeNormal :: (Eq x, Ring x) => Plane 3 x -> Line 3 x
planeNormal plane = fromMaybe (error "Plane.planeNormal: zero") do
  linePointVector plane.through (plane.direction0 >< plane.direction1)

instance (Eq x, Ring x) => HasField "normal" (Plane 3 x) (Line 3 x) where
  getField :: (Eq x, Ring x) => Plane 3 x -> Line 3 x
  getField = planeNormal

planeEquation :: (Eq x, Ring x) => Plane 3 x -> V 4 x
planeEquation plane =
  let line = plane.normal
   in V4
        (line.direction ! 0)
        (line.direction ! 1)
        (line.direction ! 2)
        ( line.direction ! 0 * plane.through.v ! 0
            + line.direction ! 1 * plane.through.v ! 1
            + line.direction ! 2 * plane.through.v ! 2
        )

instance
  (KnownNat n, Eq x, Field x, Conjugate x) =>
  PointUpon (Plane n x) n x
  where
  pointUpon :: Point n x -> Plane n x -> Bool
  pointUpon a plane =
    let Point ta = plane.through - a
        [w0, w1] = orthogonalize [plane.direction0, plane.direction1]
     in quadrance ta == zero
          || ta == projection w0 ta + projection w1 ta
