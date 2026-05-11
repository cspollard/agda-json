{-# OPTIONS --safe #-}

module Int where

open import Nat using (showℕ; showℕ-injective)
open import Data.Char using (Char)
import Data.Char as Char
open import Data.Digit using (showDigit; toDigits)
open import Data.Fin using (Fin; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.List using (List; _∷_; []; map; reverse)
import Data.List.Properties as ListP
open import Data.List.Relation.Unary.All using (All; []; _∷_; universal)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (_≤?_; suc-injective)
open import Data.Product.Base using (proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym)
open import Function.Bundles using (_↣_)

showℤ : ℤ → List Char
showℤ (+ n)    = showℕ n
showℤ -[1+ n ] = '-' ∷ showℕ (suc n)

-- showDigit d for d : Fin 10 gives '0'..'9' (codes 48-57), not '-' (code 45)
showDigit≢'-' : ∀ (d : Fin 10) → showDigit {base≤16 = _} d ≢ '-'
showDigit≢'-' zero                                                       = λ ()
showDigit≢'-' (suc zero)                                                 = λ ()
showDigit≢'-' (suc (suc zero))                                           = λ ()
showDigit≢'-' (suc (suc (suc zero)))                                     = λ ()
showDigit≢'-' (suc (suc (suc (suc zero))))                               = λ ()
showDigit≢'-' (suc (suc (suc (suc (suc zero)))))                         = λ ()
showDigit≢'-' (suc (suc (suc (suc (suc (suc zero))))))                   = λ ()
showDigit≢'-' (suc (suc (suc (suc (suc (suc (suc zero)))))))             = λ ()
showDigit≢'-' (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))       = λ ()
showDigit≢'-' (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))  = λ ()

-- Every char in showℕ n comes from showDigit (applied to a Fin 10), so none is '-'
showℕ-all-not-minus : ∀ (n : ℕ) → All (λ c → c ≢ '-') (showℕ n)
showℕ-all-not-minus n =
  AllP.map⁺ (universal showDigit≢'-' (reverse (proj₁ (toDigits 10 n))))

-- showℕ m never starts with '-'
showDigit≢dot : ∀ (d : Fin 10) → showDigit {base≤16 = _} d ≢ '.'
showDigit≢dot zero                                                       = λ ()
showDigit≢dot (suc zero)                                                 = λ ()
showDigit≢dot (suc (suc zero))                                           = λ ()
showDigit≢dot (suc (suc (suc zero)))                                     = λ ()
showDigit≢dot (suc (suc (suc (suc zero))))                               = λ ()
showDigit≢dot (suc (suc (suc (suc (suc zero)))))                         = λ ()
showDigit≢dot (suc (suc (suc (suc (suc (suc zero))))))                   = λ ()
showDigit≢dot (suc (suc (suc (suc (suc (suc (suc zero)))))))             = λ ()
showDigit≢dot (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))       = λ ()
showDigit≢dot (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = λ ()

showℕ-all-not-dot : ∀ (n : ℕ) → All (λ c → c ≢ '.') (showℕ n)
showℕ-all-not-dot n =
  AllP.map⁺ (universal showDigit≢dot (reverse (proj₁ (toDigits 10 n))))

showℕ≢'-'∷ : ∀ (m : ℕ) {ys : List Char} → showℕ m ≢ '-' ∷ ys
showℕ≢'-'∷ m {ys} eq with showℕ m | showℕ-all-not-minus m
... | c ∷ _ | (c≢'-' ∷ _) = c≢'-' (ListP.∷-injectiveˡ eq)

showℤ-injective : ∀ (i j : ℤ) → showℤ i ≡ showℤ j → i ≡ j
showℤ-injective (+ m)    (+ n)    eq = cong +_ (showℕ-injective eq)
showℤ-injective -[1+ m ] -[1+ n ] eq = cong -[1+_] (suc-injective (showℕ-injective (ListP.∷-injectiveʳ eq)))
showℤ-injective (+ m)    -[1+ _ ] eq = ⊥-elim (showℕ≢'-'∷ m eq)
showℤ-injective -[1+ m ] (+ n)    eq = ⊥-elim (showℕ≢'-'∷ n (sym eq))

ℤ↣ListChar : ℤ ↣ List Char
ℤ↣ListChar = record
  { to        = showℤ
  ; cong      = cong showℤ
  ; injective = λ {i} {j} eq → showℤ-injective i j eq
  }
