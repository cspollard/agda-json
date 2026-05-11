{-# OPTIONS --safe #-}

module Digit where

open import Data.Fin using (Fin; zero; suc)
import Data.Fin as Fin
import Data.Fin.Properties as FinP
open import Data.Char using (Char)
import Data.Char as Char
open import Data.Nat using (ℕ; _+_)
open import Data.Nat.Properties using (+-cancelʳ-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong; refl)
open import Function.Bundles using (_↣_)

-- '0' is ASCII 48; map digit d to '0' + d
digitToChar : Fin 10 → Char
digitToChar d = Char.fromℕ (Fin.toℕ d + 48)

-- Char.toℕ (Char.fromℕ (k + 48)) ≡ k + 48 holds by refl for each digit,
-- because character literals are definitionally primNatToChar of their codepoint.
toℕ-digitToChar : ∀ (d : Fin 10) → Char.toℕ (digitToChar d) ≡ Fin.toℕ d + 48
toℕ-digitToChar zero                                                                 = refl
toℕ-digitToChar (suc zero)                                                          = refl
toℕ-digitToChar (suc (suc zero))                                                    = refl
toℕ-digitToChar (suc (suc (suc zero)))                                              = refl
toℕ-digitToChar (suc (suc (suc (suc zero))))                                        = refl
toℕ-digitToChar (suc (suc (suc (suc (suc zero)))))                                  = refl
toℕ-digitToChar (suc (suc (suc (suc (suc (suc zero))))))                            = refl
toℕ-digitToChar (suc (suc (suc (suc (suc (suc (suc zero)))))))                      = refl
toℕ-digitToChar (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))                = refl
toℕ-digitToChar (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))          = refl

digitToChar-injective : ∀ {m n : Fin 10} → digitToChar m ≡ digitToChar n → m ≡ n
digitToChar-injective {m} {n} eq =
  FinP.toℕ-injective
    (+-cancelʳ-≡ 48 (Fin.toℕ m) (Fin.toℕ n)
      (trans (sym (toℕ-digitToChar m))
        (trans (cong Char.toℕ eq)
               (toℕ-digitToChar n))))

Fin10↣Char : Fin 10 ↣ Char
Fin10↣Char = record { to = digitToChar ; cong = cong digitToChar ; injective = digitToChar-injective }
