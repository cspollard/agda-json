{-# OPTIONS --safe #-}

module Nat where

open import Data.Char using (Char)
open import Data.List using (List)
open import Data.Nat using (ℕ)
open import Data.Nat.Show using (charsInBase)
open import Data.Nat.Show.Properties
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (True)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Function.Bundles using (_↣_)

-- Decimal representation of a natural number as a list of characters.
-- Uses the stdlib's charsInBase which produces MSB-first decimal digits.
showℕ : ℕ → List Char
showℕ = charsInBase 10

showℕ-injective : ∀ {m n : ℕ} → showℕ m ≡ showℕ n → m ≡ n
showℕ-injective {m} {n} = charsInBase-injective 10 m n

ℕ↣ListChar : ℕ ↣ List Char
ℕ↣ListChar = record
  { to        = showℕ
  ; cong      = cong showℕ
  ; injective = showℕ-injective
  }
