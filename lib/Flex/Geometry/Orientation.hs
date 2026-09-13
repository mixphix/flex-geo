module Flex.Geometry.Orientation where

import Flex.Geometry.Point
import Flex.Math.Category
import Flex.Math.Matrix
import Flex.Math.Module
import Flex.Math.Numbers

import Data.Bool
import Data.Eq (Eq (..))
import Data.List qualified as List
import Data.Ord (Ord (..), Ordering (..), comparing)
import Text.Show (Show)

data Orientation
  = Clockwise
  | Colinear
  | Counterclockwise
  deriving (Eq, Show)

orientation ::
  (Ord x, Subtraction x x x, Multiplication x x x) =>
  Point 2 x -> Point 2 x -> Point 2 x -> Orientation
orientation (Point p) (Point q) (Point r) = case compare (u.x * v.y) (u.y * v.x) of
  LT -> Clockwise
  EQ -> Colinear
  GT -> Counterclockwise
 where
  u = Point (q - p)
  v = Point (r - p)

isColinear ::
  (Eq x, Subtraction x x x, Multiplication x x x) =>
  Point 2 x -> Point 2 x -> Point 2 x -> Bool
isColinear (Point p) (Point q) (Point r) = (u.x * v.y) == (u.y * v.x)
 where
  u = Point (q - p)
  v = Point (r - p)

ccwCompareAroundWith ::
  (Ord x, AdditiveGroup x, Multiplication x x x) =>
  V 2 x -> Point 2 x -> Point 2 x -> Point 2 x -> Ordering
ccwCompareAroundWith z (Point c) (Point q) (Point r) =
  case ( orientation (Point c) (Point a) (Point q)
       , orientation (Point c) (Point a) (Point r)
       ) of
    (Counterclockwise, Counterclockwise) -> cmp
    (Counterclockwise, Clockwise) -> GT
    (Counterclockwise, Colinear) -> GT
    (Clockwise, Counterclockwise) -> LT
    (Clockwise, Clockwise) -> cmp
    (Clockwise, Colinear)
      | onZero (Point r) -> GT
      | otherwise -> LT
    (Colinear, Clockwise)
      | onZero (Point q) -> LT
      | otherwise -> GT
    (Colinear, Counterclockwise) -> LT
    (Colinear, Colinear) -> case (onZero (Point q), onZero (Point r)) of
      (True, True) -> EQ
      (False, False) -> EQ
      (True, False) -> LT
      (False, True) -> GT
 where
  a = c + z
  b = c + V2 (negative (z ! 1)) (z ! 0)

  onZero d = case orientation (Point c) (Point b) d of
    Counterclockwise -> False
    Clockwise -> True
    Colinear -> True

  cmp = case orientation (Point c) (Point q) (Point r) of
    Counterclockwise -> LT
    Clockwise -> GT
    Colinear -> EQ

sortAround ::
  (Ord x, Ring x, Conjugate x) =>
  Point 2 x -> [Point 2 x] -> [Point 2 x]
sortAround centre =
  List.sortBy
    (ccwCompareAroundWith (V2 one zero) centre <> comparing (quadrature centre.v . v))
