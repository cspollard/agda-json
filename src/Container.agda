{-# OPTIONS --safe #-}

module Container where

open import Data.List using (List; map)
import Data.List.Properties as ListP
open import Data.Maybe using (Maybe; map)
import Data.Maybe.Properties as MaybeP
open import Function using (_∘_; id)
open import Function.Bundles using (_↪_; mk↪; RightInverse)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans; module ≡-Reasoning)

private variable
  a b : _
  A : Set a
  B : Set b

-- Functors preserve right inverses: F from ∘ F to = F (from ∘ to) = F id = id

Maybe-↪ : A ↪ B → Maybe A ↪ Maybe B
Maybe-↪ inv = mk↪ {to = Data.Maybe.map to} {from = Data.Maybe.map from}
  λ {mx} {my} eq → begin
      Data.Maybe.map from my
    ≡⟨ cong (Data.Maybe.map from) eq ⟩
      Data.Maybe.map from (Data.Maybe.map to mx)
    ≡⟨ sym (MaybeP.map-∘ mx) ⟩
      Data.Maybe.map (from ∘ to) mx
    ≡⟨ MaybeP.map-cong strictlyInverseʳ mx ⟩
      Data.Maybe.map id mx
    ≡⟨ MaybeP.map-id mx ⟩
      mx
    ∎
  where
  open RightInverse inv using (to; from; strictlyInverseʳ)
  open ≡-Reasoning

List-↪ : A ↪ B → List A ↪ List B
List-↪ inv = mk↪ {to = Data.List.map to} {from = Data.List.map from}
  λ {xs} {ys} eq → begin
      Data.List.map from ys
    ≡⟨ cong (Data.List.map from) eq ⟩
      Data.List.map from (Data.List.map to xs)
    ≡⟨ sym (ListP.map-∘ xs) ⟩
      Data.List.map (from ∘ to) xs
    ≡⟨ ListP.map-cong strictlyInverseʳ xs ⟩
      Data.List.map id xs
    ≡⟨ ListP.map-id xs ⟩
      xs
    ∎
  where
  open RightInverse inv using (to; from; strictlyInverseʳ)
  open ≡-Reasoning

------------------------------------------------------------------------
-- Example: lift JSONNum↪ListChar through Maybe and List

open import Data.Char using (Char)
open import JSONNumber using (JSONNum; JSONNum↪ListChar)

MaybeJSONNum↪MaybeListChar : Maybe JSONNum ↪ Maybe (List Char)
MaybeJSONNum↪MaybeListChar = Maybe-↪ JSONNum↪ListChar

ListJSONNum↪ListListChar : List JSONNum ↪ List (List Char)
ListJSONNum↪ListListChar = List-↪ JSONNum↪ListChar
