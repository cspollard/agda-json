{-# OPTIONS --safe #-}

module Nat where

open import Data.Char using (Char)
open import Data.Digit using (toDigits; fromDigits)
open import Data.Fin using (Fin)
open import Data.List using (List; reverse)
import Data.List.Properties as ListP
open import Data.Nat using (ℕ)
open import Data.Nat.Show using (charsInBase)
open import Data.Nat.Show.Properties
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (proj₁; proj₂)
open import Function using (_∘_)
open import Function.Bundles using (_↣_; _↪_; mk↪)
open import Relation.Nullary.Decidable using (True)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans; module ≡-Reasoning)
open import Container using (List-↪)
open import Function.Construct.Composition using (_↪-∘_)
open import Digit using (Fin10↪Char)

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

-- MSB-first digit decomposition: to n = reverse (LSB-first digits of n)
private
  toFin : ℕ → List (Fin 10)
  toFin n = reverse (proj₁ (toDigits 10 n))

  fromFin : List (Fin 10) → ℕ
  fromFin ds = fromDigits {10} (reverse ds)

  fromFin-toFin : ∀ n → fromFin (toFin n) ≡ n
  fromFin-toFin n =
    trans (cong (fromDigits {10}) (ListP.reverse-involutive (proj₁ (toDigits 10 n))))
          (proj₂ (toDigits 10 n))

ℕ↪ListFin : ℕ ↪ List (Fin 10)
ℕ↪ListFin = mk↪ {to = toFin} {from = fromFin}
  λ {n} {ds} eq → trans (cong fromFin eq) (fromFin-toFin n)

-- Factored ℕ ↪ List Char: digits then char encoding
-- to n = map digitToChar (reverse (digits n)) = showℕ n
ℕ↪ListChar : ℕ ↪ List Char
ℕ↪ListChar = List-↪ Fin10↪Char ↪-∘ ℕ↪ListFin
