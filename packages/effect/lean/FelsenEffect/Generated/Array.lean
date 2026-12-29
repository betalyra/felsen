-- AUTO-GENERATED FROM Array.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Array

open FelsenEffect

def prepend {A : Type} (self : List A) (head : A) : List A :=
  ([head] ++ self)

def append {A : Type} (self : List A) (last : A) : List A :=
  (self ++ [last])

def isArrayEmpty {A : Type} (self : List A) : Bool :=
  ((Int.ofNat self.length) == (0 : Int))

def takeWhile {A : Type} (self : List A) (predicate : A → Int → Bool) : List A :=
  Id.run do
    let mut i := (0 : Int)
    let mut out := []
    for a in self do
      if (!(predicate a i)) then
        break
      out := out ++ [a]
      i := i + 1
    return out

def dropWhile {A : Type} (self : List A) (predicate : A → Int → Bool) : List A :=
  Id.run do
    let input := self
    let mut i := (0 : Int)
    for (__elem_input_i, _) in input.zipIdx do
      if (!(predicate __elem_input_i i)) then
        break
      i := i + 1
    return (input.drop (Int.toNat i))

def findFirstIndex {A : Type} (self : List A) (predicate : A → Int → Bool) : Option Int :=
  Id.run do
    let mut i := (0 : Int)
    for a in self do
      if (predicate a i) then
        return (Option.some i)
      i := i + 1
    return Option.none

def of {A : Type} (a : A) : List A :=
  [a]

def flatMap {A B : Type} (self : List A) (f : A → Int → List B) : List B :=
  Id.run do
    if (self.isEmpty) then
      return []
    let mut out := []
    for (__elem_self_i, __idx_i) in self.zipIdx do
      let i : Int := Int.ofNat __idx_i
      let inner := (f __elem_self_i i)
      for (__elem_inner_j, _) in inner.zipIdx do
        out := out ++ [__elem_inner_j]
    return out

def filter {A : Type} (self : List A) (predicate : A → Int → Bool) : List A :=
  Id.run do
    let as := self
    let mut out := []
    for (__elem_as_i, __idx_i) in as.zipIdx do
      let i : Int := Int.ofNat __idx_i
      if (predicate __elem_as_i i) then
        out := out ++ [__elem_as_i]
    return out

end FelsenEffect.Generated.Array
