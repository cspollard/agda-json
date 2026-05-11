# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Helpful text files of the agda stdlib are available at

/Users/cspollard/Programming/agda-stdlib/doc/txt

## Guidelines

- Always use the agda MCP -- avoid calling `agda` directly.
- It's in general easier to work in small chunks: define the lemmas we need to achieve the final proof, and leave them as holes.
- Fill in holes bit-by-bit. Don't try to one-shot big, complex proofs. The power of the agda MCP is that it helps you fill in holes as you go!


## Project Goal

Prove in Agda that there exists an injection `Float ↪ List Char` that produces valid JSON number strings, and use this as the basis for a JSON number parser. The round-trip (serialize then parse) should recover the original float.

## Agda MCP Workflow

This project uses an Agda MCP server. The interactive proof workflow is:

1. Write a `.agda` file with holes (`?` or `{! !}`)
2. Call `mcp__agda__load_file` to typecheck and register holes
3. Call `mcp__agda__get_goals` to see open holes and their types
4. Fill holes with `mcp__agda__give`, `mcp__agda__refine`, `mcp__agda__auto`, or `mcp__agda__case_split`
5. After any tool that modifies the file, call `mcp__agda__load_file` again to refresh hole IDs

Other useful tools: `mcp__agda__get_context`, `mcp__agda__get_goal_type`, `mcp__agda__infer_type`, `mcp__agda__search_about`, `mcp__agda__compute_normal_form`, `mcp__agda__get_module_contents`.

## Current Status

- ✅ `Digit.agda` — `Fin 10 ↣ Char` complete
- ✅ `Nat.agda` — `ℕ ↣ List Char` via `charsInBase 10` complete
- ✅ `Int.agda` — `ℤ ↣ List Char` complete; also exports `showDigit≢'-'`, `showDigit≢dot`, `showℕ-all-not-minus`, `showℕ-all-not-dot`, `showℕ≢'-'∷`
- 🔧 `JSONNumber.agda` — in progress (see below)
- ✅ `Float.agda` — `Float ↣ List Char` via `primFloatToWord64` + `showℕ` complete

## Planned Proof Structure

Files should live in `/Users/cspollard/Programming/mcp-agda-test/src/`.

### Step 1 — `Digit.agda` ✅
### Step 2 — `Nat.agda` ✅
### Step 3 — `Int.agda` ✅
### Step 5 — `Float.agda` ✅

### Step 4+6 — `JSONNumber.agda`: Structured JSON number + parser (merged)

**JSONNum design** (note: original 5-field design was non-injective — `showExp nothing _ = []` and `showExp (just s) nothing = []` both produce `[]`):
```agda
record JSONNum : Set where
  constructor mkJSONNum
  field
    negative : Bool
    intPart  : ℕ
    fracPart : Maybe ℕ
    expPart  : Maybe (Bool × ℕ)  -- Just (true,n)=e-n, Just (false,n)=e+n
```

**Proof strategy — left-inverse parser:**
1. Define `parse : List Char → Maybe JSONNum`
2. Prove `parse-serialize : ∀ n → parse (serialize n) ≡ just n`
3. `serialize-injective` is a one-liner: `just-injective (trans (sym (parse-serialize m)) (trans (cong parse eq) (parse-serialize n)))`

**Parser structure (LL(1), one char lookahead):**
- `parseSign`: `-` → true, anything else → false
- `splitDigits`: `takeWhile isDigit? / dropWhile isDigit?`
- `digitsToℕ`: inverse of `showℕ` (need `digitsToℕ (showℕ n) ≡ n`)
- `parseFrac`: `.` → parse digit run, else nothing
- `parseExp`: `e` → parse sign char + digit run, else nothing

**Key lemmas needed:**
- `digitsToℕ-showℕ : ∀ n → digitsToℕ (showℕ n) ≡ n` — left inverse for natural number serialization
- `splitDigits-showℕ : ∀ n rest → NonDigitPrefix rest → splitDigits (showℕ n ++ rest) ≡ (showℕ n , rest)` — digit run terminates at separator
- Component round-trips: `parseSign∘showSign`, `parseFrac∘showFrac`, `parseExp∘showExp`

## Key Library Imports

```agda
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.Nat using (ℕ; _+_; _*_)
open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.Char using (Char; toNat; fromNat)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false)
open import Data.String using (String; toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Function.Bundles using (_↪_)
open import Agda.Builtin.Float using (primShowFloat; primFloatToWord64)
```


# Notes:

All files should have the `{-# OPTIONS --safe #-}` header to avoid postulates
and other problems.
