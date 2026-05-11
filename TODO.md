# Code Pain Points / Refactoring TODO

## Int.agda

- [ ] **Wrong comment on line 45**: Says "showℕ m never starts with '-'" but the lemma below is `showDigit≢dot`.
- [ ] **Duplicate 10-case exhaustion proofs**: `showDigit≢'-'` and `showDigit≢dot` are structurally identical — same pattern match on all 10 `Fin 10` constructors, just comparing against a different character. Could unify via a `showDigit-in-range : ∀ d → 48 ≤ toNat (showDigit d) × toNat (showDigit d) ≤ 57` lemma, then derive `≢ '-'` (45) and `≢ '.'` (46) from the bounds.
- [ ] **Duplicate `All`-style lemmas**: `showℕ-all-not-minus` and `showℕ-all-not-dot` have identical proof structure, differing only in which `≢` fact they use.

## JSONNumber.agda

- [ ] **`isDigit` defined by 10-way disjunction**: The hand-rolled `isDigit c = (c == '0') ∨ ... ∨ (c == '9')` could be replaced by a stdlib range check on `toNat c`.
- [ ] **`showDigit-T-isDigit` / `showDigit-charVal`**: Both are 10-case `with d` exhaustions returning `tt`/`refl`. Could be derived from a single `toℕ-showDigit` characterisation plus the range bound.
- [ ] **`¬isDigit-dot/e/minus/plus`**: Four nearly identical single-line proofs. Could be generated from a shared `¬isDigit-by-refutation` pattern or collapsed into one `¬isDigit-separators` proof.
- [ ] **`NonMinusPrefix` vs `NonDotPrefix`**: Near-duplicate predicate definitions. Generalise to `NonPrefix : Char → List Char → Set` (or just use `∀ x ∈ xs → x ≢ c`).
- [ ] **`takeWhile-allP-ndp` / `dropWhile-allP-ndp`**: Near-duplicate lemmas differing only in which arm of the `with isDigit x` case they use.
- [ ] **`takeWhile-allDigits` / `dropWhile-allDigits`**: Partially duplicate the above `allP-ndp` variants — could be unified or derived.
- [ ] **`parseExpSign-showExpSign false/true`**: Two cases identical up to `false`/`true` in the `cong (λ k → _ , k)` wrapper. Could abstract to one proof with a bool argument.
- [ ] **`parse-serialize false/true`**: The `true` case is a strict subset of the `false` case (no `parseSign` rewrite needed). Could share a helper that handles the body after the sign.
- [ ] **`test-reasoning` lingering**: A test lemma `test-reasoning : ...` still present in the file. Should be removed.
- [ ] **Unused `parseSign-true`**: `parseSign-true` reduces to `refl` and is never used in the final proof — remove or inline.
- [ ] **`parseExpSign-showExpSign` dummy argument**: Takes a `NonDigitPrefix []` argument that is always `tt` at every call site — can be dropped.
- [ ] **Misplaced helpers**: `ndp-frac-exp` and `null-showℕ` appear after `parseExp-showExp` but logically belong with the prefix/nonempty lemmas.
- [ ] **Naming inconsistency**: `ndp-frac-exp` follows no established suffix convention; compare `showFrac-ndp`, `showExp-ndp` — should be `showFracExp-ndp` or similar.

## Digit.agda

- [ ] **`digitToChar` duplicates `showDigit`**: The hand-rolled `digitToChar` may be equivalent to `showDigit` from `Data.Digit`. If so, `JSONNumber.agda` could import `showDigit` directly and drop `Digit.agda`.
- [ ] **`toℕ-digitToChar`**: 10-case all-`refl` proof — same shape as `showDigit-charVal` in `JSONNumber.agda`; they might be the same lemma stated twice.

## Cross-file

- [ ] **Four separate 10-case `Fin 10` proofs** across `Int.agda` and `JSONNumber.agda` could all be derived from one `showDigit-range` lemma bounding `toNat (showDigit d)` between 48 and 57.
- [ ] **Inconsistent pair decomposition style**: `∷-injectiveˡ/ʳ` in `Int.agda` vs `cong₂` / `proj₁`+`proj₂` in `JSONNumber.agda`.
- [ ] **Long `suc` chains in `showDigit≢'-'` / `showDigit≢dot`**: Pattern-matching via `suc (suc (suc ...))` up to depth 9 is unreadable. Prefer `decide` / `norm-num`-style automation or a single range proof.
- [ ] **Long `trans` chains in `digitsToℕ-fromDigits`**: A 7-step `trans (trans (trans ...))` tower is hard to follow. Rewrite using `≡-Reasoning` (`begin ... ∎`) or restructure the lemma to avoid manual stepping.
- [ ] **Manual `suc-injective` chains in `Int.agda`**: Injectivity proofs use repeated `suc-injective` peeling instead of `ℕ` or `Fin` decidable equality.
