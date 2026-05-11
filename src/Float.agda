{-# OPTIONS --safe #-}

module Float where

open import Agda.Builtin.Float using (Float; primFloatToWord64)
open import Agda.Builtin.Float.Properties using (primFloatToWord64Injective)
open import Agda.Builtin.Word using (Word64; primWord64ToNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)
open import Data.Char using (Char)
open import Data.List using (List)
import Data.Maybe as Maybe
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Nat using (showℕ; showℕ-injective)
open import Data.Nat.Properties using (suc-injective)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Function using (_∘_)
open import Function.Bundles using (_↣_)

-- Map the IEEE 754 bit pattern to ℕ:
--   nothing (canonical NaN)    ↦ 0
--   just w  (all other floats) ↦ suc (primWord64ToNat w)
-- Offset by suc ensures the two cases are disjoint.
floatToℕ : Float → ℕ
floatToℕ f = Maybe.maybe (suc ∘ primWord64ToNat) 0 (primFloatToWord64 f)

-- Each component is injective, so the composition is.
floatToℕ-injective : ∀ {x y : Float} → floatToℕ x ≡ floatToℕ y → x ≡ y
floatToℕ-injective {x} {y} eq = primFloatToWord64Injective x y (aux eq)
  where
  aux : ∀ {mx my : Maybe Word64}
        → Maybe.maybe (suc ∘ primWord64ToNat) 0 mx
          ≡ Maybe.maybe (suc ∘ primWord64ToNat) 0 my
        → mx ≡ my
  aux {nothing} {nothing} _    = refl
  aux {just wx} {just wy} heq  = cong just (primWord64ToNatInjective wx wy (suc-injective heq))
  aux {nothing} {just _}  ()
  aux {just _}  {nothing} ()

-- showFloat encodes the bit pattern as a decimal integer, giving a valid JSON number string.
showFloat : Float → List Char
showFloat = showℕ ∘ floatToℕ

showFloat-injective : ∀ {x y : Float} → showFloat x ≡ showFloat y → x ≡ y
showFloat-injective eq = floatToℕ-injective (showℕ-injective eq)

Float↣ListChar : Float ↣ List Char
Float↣ListChar = record
  { to        = showFloat
  ; cong      = cong showFloat
  ; injective = showFloat-injective
  }
