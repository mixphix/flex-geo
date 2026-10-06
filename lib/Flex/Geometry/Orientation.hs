module Flex.Geometry.Orientation
  ( Orientation (..)
  , orientation
  , colinear
  , aroundWith
  , around
  , sortAroundOn
  , sortAround
  ) where

import Flex.Geometry.Point
import Flex.Math
import Flex.Math.Module

import Data.Bool
import Data.Function (on)
import Data.List qualified as List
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

colinear ::
  (Eq x, Subtraction x x x, Multiplication x x x) =>
  Point 2 x -> Point 2 x -> Point 2 x -> Bool
colinear (Point p) (Point q) (Point r) = (u.x * v.y) == (u.y * v.x)
 where
  u = Point (q - p)
  v = Point (r - p)

aroundWith ::
  (Ord x, AdditiveGroup x, Multiplication x x x) =>
  V 2 x -> Point 2 x -> Point 2 x -> Point 2 x -> Ordering
aroundWith z c q r = case (orientation c a q, orientation c a r) of
  (Counterclockwise, Counterclockwise) -> cmp
  (Counterclockwise, Clockwise) -> GT
  (Counterclockwise, Colinear) -> GT
  (Clockwise, Counterclockwise) -> LT
  (Clockwise, Clockwise) -> cmp
  (Clockwise, Colinear)
    | onZero r -> GT
    | otherwise -> LT
  (Colinear, Clockwise)
    | onZero q -> LT
    | otherwise -> GT
  (Colinear, Counterclockwise) -> LT
  (Colinear, Colinear) -> case (onZero q, onZero r) of
    (True, True) -> EQ
    (False, False) -> EQ
    (True, False) -> LT
    (False, True) -> GT
 where
  a = c +. z
  b = c +. V2 (negative (z ! 1)) (z ! 0)

  onZero d = case orientation c b d of
    Counterclockwise -> False
    _ -> True

  cmp = case orientation c q r of
    Counterclockwise -> LT
    Colinear -> EQ
    Clockwise -> GT

around ::
  (Ord x, AdditiveGroup x, Multiplicative x) =>
  Point 2 x -> Point 2 x -> Point 2 x -> Ordering
around = aroundWith (V2 one zero)

sortAroundOn ::
  (Ord x, Ring x, Conjugate x) =>
  Point 2 x -> (y -> Point 2 x) -> [y] -> [y]
sortAroundOn centre y_Px =
  List.sortBy
    ( on (aroundWith (V2 one zero) centre) y_Px
        <> comparing (quadrature centre.v . (.v) . y_Px)
    )

sortAround ::
  (Ord x, Ring x, Conjugate x) =>
  Point 2 x -> [Point 2 x] -> [Point 2 x]
sortAround centre = sortAroundOn centre id
