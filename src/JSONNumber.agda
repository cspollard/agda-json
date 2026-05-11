{-# OPTIONS --safe #-}

module JSONNumber where

open import Data.Bool using (Bool; true; false; T; T?; if_then_else_)
open import Data.Char using (Char)
import Data.Char as Char
open import Data.Digit using (showDigit; toDigits; fromDigits)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; _∷_; []; _++_; map; reverse; null; foldl)
import Data.List.Properties as ListP
open import Data.List.Base using (takeWhile; dropWhile)
open import Data.List.Relation.Unary.All using (All; _∷_; []; universal)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _∸_; _*_; _+_)
open import Data.Nat.Properties using (*-comm; +-comm)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Nat using (showℕ; showℕ-injective)
open import Int using (showDigit≢'-'; showDigit≢dot; showℕ-all-not-minus; showℕ-all-not-dot; showℕ≢'-'∷)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)
open import Function using (_∘_)
open import Relation.Nullary using (¬_; yes; no; does; Dec)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Char.Properties using (_≟_)
open import Function.Bundles using (_↣_)
open import Data.Empty using (⊥-elim)

------------------------------------------------------------------------
-- JSONNum record

record JSONNum : Set where
  constructor mkJSONNum
  field
    negative : Bool
    intPart  : ℕ
    fracPart : Maybe ℕ
    expPart  : Maybe (Bool × ℕ)  -- Just (true, n) = e-n, Just (false, n) = e+n

open JSONNum

------------------------------------------------------------------------
-- Serialization

showSign : Bool → List Char
showSign true  = '-' ∷ []
showSign false = []

showFrac : Maybe ℕ → List Char
showFrac nothing  = []
showFrac (just n) = '.' ∷ showℕ n

showExpSign : Bool → List Char
showExpSign true  = '-' ∷ []
showExpSign false = '+' ∷ []

showExp : Maybe (Bool × ℕ) → List Char
showExp nothing        = []
showExp (just (s , n)) = 'e' ∷ showExpSign s ++ showℕ n

serialize : JSONNum → List Char
serialize r =
  showSign (negative r) ++
  showℕ (intPart r) ++
  showFrac (fracPart r) ++
  showExp (expPart r)

------------------------------------------------------------------------
-- Digit predicate

isDigit : Char → Bool
isDigit c = ⌊ '0' ≟ c ⌋ Data.Bool.∨
            ⌊ '1' ≟ c ⌋ Data.Bool.∨ ⌊ '2' ≟ c ⌋ Data.Bool.∨
            ⌊ '3' ≟ c ⌋ Data.Bool.∨ ⌊ '4' ≟ c ⌋ Data.Bool.∨
            ⌊ '5' ≟ c ⌋ Data.Bool.∨ ⌊ '6' ≟ c ⌋ Data.Bool.∨
            ⌊ '7' ≟ c ⌋ Data.Bool.∨ ⌊ '8' ≟ c ⌋ Data.Bool.∨
            ⌊ '9' ≟ c ⌋
  where open import Data.Bool using (_∨_)

-- Decidable version, for use with takeWhile / dropWhile
isDigit? : (c : Char) → Dec (T (isDigit c))
isDigit? c = T? (isDigit c)

-- Separation condition: a list whose head (if any) is not a digit
NonDigitPrefix : List Char → Set
NonDigitPrefix []      = ⊤
NonDigitPrefix (c ∷ _) = ¬ T (isDigit c)

------------------------------------------------------------------------
-- Key digit lemmas

-- Every showDigit output is a digit character
showDigit-T-isDigit : ∀ (d : Fin 10) → T (isDigit (showDigit {base≤16 = _} d))
showDigit-T-isDigit zero                                                        = tt
showDigit-T-isDigit (suc zero)                                                  = tt
showDigit-T-isDigit (suc (suc zero))                                            = tt
showDigit-T-isDigit (suc (suc (suc zero)))                                      = tt
showDigit-T-isDigit (suc (suc (suc (suc zero))))                                = tt
showDigit-T-isDigit (suc (suc (suc (suc (suc zero)))))                          = tt
showDigit-T-isDigit (suc (suc (suc (suc (suc (suc zero))))))                    = tt
showDigit-T-isDigit (suc (suc (suc (suc (suc (suc (suc zero)))))))              = tt
showDigit-T-isDigit (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))        = tt
showDigit-T-isDigit (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))  = tt

-- All chars in showℕ n are digits
showℕ-all-isDigit : ∀ (n : ℕ) → All (T ∘ isDigit) (showℕ n)
showℕ-all-isDigit n =
  AllP.map⁺ (universal showDigit-T-isDigit (reverse (proj₁ (toDigits 10 n))))

-- Separator characters are not digits
¬isDigit-dot   : ¬ T (isDigit '.')
¬isDigit-dot   ()

¬isDigit-e     : ¬ T (isDigit 'e')
¬isDigit-e     ()

¬isDigit-minus : ¬ T (isDigit '-')
¬isDigit-minus ()

¬isDigit-plus  : ¬ T (isDigit '+')
¬isDigit-plus  ()

-- showFrac and showExp always start with a non-digit (or are empty)
showFrac-ndp : ∀ f → NonDigitPrefix (showFrac f)
showFrac-ndp nothing  = tt
showFrac-ndp (just _) = ¬isDigit-dot

showExp-ndp : ∀ e → NonDigitPrefix (showExp e)
showExp-ndp nothing        = tt
showExp-ndp (just (_ , _)) = ¬isDigit-e

-- Non-minus-prefix: head is not '-' (or list is empty)
NonMinusPrefix : List Char → Set
NonMinusPrefix []      = ⊤
NonMinusPrefix (c ∷ _) = c ≢ '-'

-- Non-dot-prefix: head is not '.' (or list is empty)
NonDotPrefix : List Char → Set
NonDotPrefix []      = ⊤
NonDotPrefix (c ∷ _) = c ≢ '.'

-- showℕ starts with a digit, never '-'
showℕ-nmp : ∀ n → NonMinusPrefix (showℕ n)
showℕ-nmp n with showℕ n | showℕ-all-not-minus n
... | []     | []         = tt
... | c ∷ _  | (c≢- ∷ _) = c≢-

-- showFrac never starts with '-' (starts with '.' or is empty)
showFrac-nmp : ∀ f → NonMinusPrefix (showFrac f)
showFrac-nmp nothing  = tt
showFrac-nmp (just _) = λ ()

-- showExp never starts with '-' (starts with 'e' or is empty)
showExp-nmp : ∀ e → NonMinusPrefix (showExp e)
showExp-nmp nothing        = tt
showExp-nmp (just (_ , _)) = λ ()

-- showExp never starts with '.' (starts with 'e' or is empty)
showExp-nddp : ∀ e → NonDotPrefix (showExp e)
showExp-nddp nothing        = tt
showExp-nddp (just (_ , _)) = λ ()

-- showℕ n ++ rest doesn't start with '-' (showℕ head is a digit; if empty, fallback)
showℕ++-nmp : ∀ n rest → NonMinusPrefix rest → NonMinusPrefix (showℕ n ++ rest)
showℕ++-nmp n rest nmp-rest with showℕ n | showℕ-all-not-minus n
... | []    | []         = nmp-rest
... | c ∷ _ | (c≢- ∷ _) = c≢-

-- showFrac ++ showExp never starts with '-'
showFracExp-nmp : ∀ frac exp → NonMinusPrefix (showFrac frac ++ showExp exp)
showFracExp-nmp nothing  exp = showExp-nmp exp
showFracExp-nmp (just _) exp = λ ()

------------------------------------------------------------------------
-- takeWhile / dropWhile split lemma

-- takeWhile P? (xs ++ ys) ≡ xs when All P xs and NonDigitPrefix ys
takeWhile-allP-ndp : ∀ xs ys
  → All (T ∘ isDigit) xs
  → NonDigitPrefix ys
  → takeWhile isDigit? (xs ++ ys) ≡ xs
takeWhile-allP-ndp []       []       _          _   = refl
takeWhile-allP-ndp []       (c ∷ _)  _          ndp with isDigit c
... | true  = ⊥-elim (ndp tt)
... | false = refl
takeWhile-allP-ndp (x ∷ xs) ys       (px ∷ pxs) ndp with isDigit x
... | true  = cong (x ∷_) (takeWhile-allP-ndp xs ys pxs ndp)
... | false = ⊥-elim px

-- dropWhile P? (xs ++ ys) ≡ ys when All P xs and NonDigitPrefix ys
dropWhile-allP-ndp : ∀ xs ys
  → All (T ∘ isDigit) xs
  → NonDigitPrefix ys
  → dropWhile isDigit? (xs ++ ys) ≡ ys
dropWhile-allP-ndp []       []       _          _   = refl
dropWhile-allP-ndp []       (c ∷ _)  _          ndp with isDigit c
... | true  = ⊥-elim (ndp tt)
... | false = refl
dropWhile-allP-ndp (x ∷ xs) ys       (px ∷ pxs) ndp with isDigit x
... | true  = dropWhile-allP-ndp xs ys pxs ndp
... | false = ⊥-elim px

-- Combined: splitDigits recovers showℕ n exactly
splitDigits-showℕ : ∀ n rest
  → NonDigitPrefix rest
  → ( takeWhile isDigit? (showℕ n ++ rest) ≡ showℕ n
    × dropWhile isDigit? (showℕ n ++ rest) ≡ rest )
splitDigits-showℕ n rest ndp =
  takeWhile-allP-ndp (showℕ n) rest (showℕ-all-isDigit n) ndp ,
  dropWhile-allP-ndp (showℕ n) rest (showℕ-all-isDigit n) ndp

-- takeWhile / dropWhile on an all-digit list
takeWhile-allDigits : ∀ (xs : List Char) → All (T ∘ isDigit) xs → takeWhile isDigit? xs ≡ xs
takeWhile-allDigits []       _          = refl
takeWhile-allDigits (x ∷ xs) (px ∷ pxs) with isDigit x
... | true  = cong (x ∷_) (takeWhile-allDigits xs pxs)
... | false = ⊥-elim px

dropWhile-allDigits : ∀ (xs : List Char) → All (T ∘ isDigit) xs → dropWhile isDigit? xs ≡ []
dropWhile-allDigits []       _          = refl
dropWhile-allDigits (x ∷ xs) (px ∷ pxs) with isDigit x
... | true  = dropWhile-allDigits xs pxs
... | false = ⊥-elim px

------------------------------------------------------------------------
-- digitsToℕ: left inverse of showℕ

-- Convert a digit char to its natural number value (0-9)
charVal : Char → ℕ
charVal c = Char.toℕ c ∸ 48

-- showDigit d has char code 48 + toℕ d
showDigit-charVal : ∀ (d : Fin 10) → charVal (showDigit {base≤16 = _} d) ≡ toℕ d
showDigit-charVal zero                                                        = refl
showDigit-charVal (suc zero)                                                  = refl
showDigit-charVal (suc (suc zero))                                            = refl
showDigit-charVal (suc (suc (suc zero)))                                      = refl
showDigit-charVal (suc (suc (suc (suc zero))))                                = refl
showDigit-charVal (suc (suc (suc (suc (suc zero)))))                          = refl
showDigit-charVal (suc (suc (suc (suc (suc (suc zero))))))                    = refl
showDigit-charVal (suc (suc (suc (suc (suc (suc (suc zero)))))))              = refl
showDigit-charVal (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))        = refl
showDigit-charVal (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))  = refl

-- Convert MSB-first digit chars to ℕ (Horner's rule)
digitsToℕ : List Char → ℕ
digitsToℕ = foldl (λ acc c → 10 * acc + charVal c) 0

-- Key helper: Horner evaluation of (map showDigit (reverse ds)) equals fromDigits ds
digitsToℕ-fromDigits : ∀ (ds : List (Fin 10))
  → digitsToℕ (map showDigit (reverse ds)) ≡ fromDigits ds
digitsToℕ-fromDigits [] = refl
digitsToℕ-fromDigits (d ∷ ds) =
  trans step1 (trans step2 (trans step3 (trans step4 (trans step5 (trans step6 step7)))))
  where
  open ListP using (reverse-++; map-++; foldl-++)
  iH    = digitsToℕ-fromDigits ds
  ys    = map showDigit (reverse ds)
  step1 = cong (digitsToℕ ∘ map showDigit) (reverse-++ (d ∷ []) ds)
  step2 = cong digitsToℕ (map-++ showDigit (reverse ds) (d ∷ []))
  step3 = foldl-++ (λ acc c → 10 * acc + charVal c) 0 ys (showDigit d ∷ [])
  step4 = cong (λ k → 10 * digitsToℕ ys + k) (showDigit-charVal d)
  step5 = cong (λ x → 10 * x + toℕ d) iH
  step6 = cong (λ k → k + toℕ d) (*-comm 10 (fromDigits ds))
  step7 = +-comm (fromDigits ds * 10) (toℕ d)

-- digitsToℕ is the left inverse of showℕ
digitsToℕ-showℕ : ∀ n → digitsToℕ (showℕ n) ≡ n
digitsToℕ-showℕ n = trans (digitsToℕ-fromDigits (proj₁ (toDigits 10 n))) (proj₂ (toDigits 10 n))

-- showℕ is never empty (needed for parse's null check)
showℕ-nonempty : ∀ n → showℕ n ≢ []
showℕ-nonempty n eq = aux (subst (λ m → showℕ m ≡ []) n≡0 eq)
  where
  n≡0 : n ≡ 0
  n≡0 = trans (sym (digitsToℕ-showℕ n)) (cong digitsToℕ eq)
  aux : showℕ 0 ≢ []
  aux ()

------------------------------------------------------------------------
-- Parser

parseSign : List Char → Bool × List Char
parseSign []       = (false , [])
parseSign (c ∷ cs) with c ≟ '-'
... | yes _ = (true  , cs)
... | no  _ = (false , c ∷ cs)

parseFrac : List Char → Maybe ℕ × List Char
parseFrac [] = (nothing , [])
parseFrac (c ∷ cs) with c ≟ '.'
... | yes _ = let ds   = takeWhile isDigit? cs
                  rest = dropWhile isDigit? cs
              in (just (digitsToℕ ds) , rest)
... | no  _ = (nothing , c ∷ cs)

parseExpSign : List Char → Maybe (Bool × ℕ) × List Char
parseExpSign ('-' ∷ cs) =
  let ds   = takeWhile isDigit? cs
      rest = dropWhile isDigit? cs
  in (just (true  , digitsToℕ ds) , rest)
parseExpSign ('+' ∷ cs) =
  let ds   = takeWhile isDigit? cs
      rest = dropWhile isDigit? cs
  in (just (false , digitsToℕ ds) , rest)
parseExpSign cs = (nothing , cs)

parseExp : List Char → Maybe (Bool × ℕ) × List Char
parseExp ('e' ∷ cs) = parseExpSign cs
parseExp cs         = (nothing , cs)

parse : List Char → Maybe JSONNum
parse cs =
  let (neg  , cs₁) = parseSign cs
      ds            = takeWhile isDigit? cs₁
      cs₂           = dropWhile isDigit? cs₁
  in if null ds then nothing
     else
       let (frac , cs₃) = parseFrac cs₂
           (expt , cs₄) = parseExp  cs₃
       in if null cs₄ then just (mkJSONNum neg (digitsToℕ ds) frac expt)
          else nothing

------------------------------------------------------------------------
-- Round-trip lemmas (parse ∘ serialize ≡ just)

-- Round-trip for the sign
parseSign-true : ∀ rest → parseSign ('-' ∷ rest) ≡ (true , rest)
parseSign-true _ = refl

parseSign-false : ∀ rest → NonMinusPrefix rest → parseSign rest ≡ (false , rest)
parseSign-false []       _   = refl
parseSign-false (c ∷ cs) nmp with c ≟ '-'
... | yes refl = ⊥-elim (nmp refl)
... | no  _    = refl

-- showFrac produces a NonDigitPrefix ++ showExp produces a NonDigitPrefix,
-- so showℕ int part is exactly the digit run
parseFrac-showFrac : ∀ frac rest
  → NonDigitPrefix rest
  → NonDotPrefix rest
  → parseFrac (showFrac frac ++ rest) ≡ (frac , rest)
parseFrac-showFrac nothing  []       _    _    = refl
parseFrac-showFrac nothing  (c ∷ cs) _    nddp with c ≟ '.'
... | yes p = ⊥-elim (nddp p)
... | no  _ = refl
parseFrac-showFrac (just n) rest     ndp  _    =
  cong₂ (λ a b → just a , b)
        (trans (cong digitsToℕ (proj₁ (splitDigits-showℕ n rest ndp))) (digitsToℕ-showℕ n))
        (proj₂ (splitDigits-showℕ n rest ndp))

parseExpSign-showExpSign : ∀ s n → NonDigitPrefix [] → parseExpSign (showExpSign s ++ showℕ n) ≡ (just (s , n) , [])
parseExpSign-showExpSign false n _ =
  cong₂ (λ a b → just a , b)
        (cong (λ k → false , k) (trans (cong digitsToℕ (takeWhile-allDigits (showℕ n) (showℕ-all-isDigit n))) (digitsToℕ-showℕ n)))
        (dropWhile-allDigits (showℕ n) (showℕ-all-isDigit n))
parseExpSign-showExpSign true  n _ =
  cong₂ (λ a b → just a , b)
        (cong (λ k → true , k) (trans (cong digitsToℕ (takeWhile-allDigits (showℕ n) (showℕ-all-isDigit n))) (digitsToℕ-showℕ n)))
        (dropWhile-allDigits (showℕ n) (showℕ-all-isDigit n))

parseExp-showExp : ∀ e → parseExp (showExp e) ≡ (e , [])
parseExp-showExp nothing        = refl
parseExp-showExp (just (s , n)) = parseExpSign-showExpSign s n tt
  -- 'e' consumed; need parseExpSign-showExpSign

-- NonDigitPrefix of showFrac frac ++ showExp expt
ndp-frac-exp : ∀ frac expt → NonDigitPrefix (showFrac frac ++ showExp expt)
ndp-frac-exp nothing  expt = showExp-ndp expt
ndp-frac-exp (just _) expt = ¬isDigit-dot

-- null (showℕ n) ≡ false  (showℕ n is always non-empty)
null-showℕ : ∀ n → null (showℕ n) ≡ false
null-showℕ n with showℕ n | showℕ-nonempty n
... | []    | absurd = ⊥-elim (absurd refl)
... | _ ∷ _ | _      = refl

-- Full round-trip
parse-serialize : ∀ r → parse (serialize r) ≡ just r
parse-serialize (mkJSONNum false int frac expt)
  rewrite parseSign-false (showℕ int ++ showFrac frac ++ showExp expt)
              (showℕ++-nmp int (showFrac frac ++ showExp expt) (showFracExp-nmp frac expt))
        | proj₁ (splitDigits-showℕ int (showFrac frac ++ showExp expt) (ndp-frac-exp frac expt))
        | proj₂ (splitDigits-showℕ int (showFrac frac ++ showExp expt) (ndp-frac-exp frac expt))
        | null-showℕ int
        | parseFrac-showFrac frac (showExp expt) (showExp-ndp expt) (showExp-nddp expt)
        | parseExp-showExp expt
        | digitsToℕ-showℕ int
  = refl
parse-serialize (mkJSONNum true int frac expt)
  rewrite proj₁ (splitDigits-showℕ int (showFrac frac ++ showExp expt) (ndp-frac-exp frac expt))
        | proj₂ (splitDigits-showℕ int (showFrac frac ++ showExp expt) (ndp-frac-exp frac expt))
        | null-showℕ int
        | parseFrac-showFrac frac (showExp expt) (showExp-ndp expt) (showExp-nddp expt)
        | parseExp-showExp expt
        | digitsToℕ-showℕ int
  = refl

------------------------------------------------------------------------
-- Injectivity via the round-trip

serialize-injective : ∀ {m n : JSONNum} → serialize m ≡ serialize n → m ≡ n
serialize-injective {m} {n} eq =
  just-injective (trans (sym (parse-serialize m)) (trans (cong parse eq) (parse-serialize n)))

------------------------------------------------------------------------
-- Package as injection

JSONNum↣ListChar : JSONNum ↣ List Char
JSONNum↣ListChar = record
  { to        = serialize
  ; cong      = cong serialize
  ; injective = serialize-injective
  }
