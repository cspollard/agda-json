{-# OPTIONS --safe #-}

module Digit where

open import Data.Digit using (showDigit)
open import Data.Digit.Properties using (showDigit-injective)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Patterns
open import Data.Char using (Char)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong; refl)
open import Function.Bundles using (_↣_; _↪_; mk↪)

digitToChar : Fin 10 → Char
digitToChar = showDigit {base≤16 = _}

digitToChar-injective : ∀ {m n : Fin 10} → digitToChar m ≡ digitToChar n → m ≡ n
digitToChar-injective {m} {n} = showDigit-injective 10 m n

charToDigit : Char → Fin 10
charToDigit '0' = 0F
charToDigit '1' = 1F
charToDigit '2' = 2F
charToDigit '3' = 3F
charToDigit '4' = 4F
charToDigit '5' = 5F
charToDigit '6' = 6F
charToDigit '7' = 7F
charToDigit '8' = 8F
charToDigit '9' = 9F
charToDigit _   = 0F

charToDigit-digitToChar : ∀ (d : Fin 10) → charToDigit (digitToChar d) ≡ d
charToDigit-digitToChar 0F = refl
charToDigit-digitToChar 1F = refl
charToDigit-digitToChar 2F = refl
charToDigit-digitToChar 3F = refl
charToDigit-digitToChar 4F = refl
charToDigit-digitToChar 5F = refl
charToDigit-digitToChar 6F = refl
charToDigit-digitToChar 7F = refl
charToDigit-digitToChar 8F = refl
charToDigit-digitToChar 9F = refl

Fin10↣Char : Fin 10 ↣ Char
Fin10↣Char = record { to = digitToChar ; cong = cong digitToChar ; injective = digitToChar-injective }

Fin10↪Char : Fin 10 ↪ Char
Fin10↪Char = mk↪ {to = digitToChar} {from = charToDigit}
  λ eq → trans (cong charToDigit eq) (charToDigit-digitToChar _)
