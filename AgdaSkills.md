# Agda MCP Workflow Guide for LLMs

A practical guide to efficient, incremental Agda proof development using the MCP tools.

---

## Core Principle: Types First, Proofs Second

Never try to write a complete proof in one shot. The workflow is always:

1. Write the **type signature** (what you want to prove)
2. Put a **hole** (`?`) for the body
3. Load and inspect — confirm the type is what you intended
4. Fill the hole **incrementally**, one step at a time

This catches misunderstandings early (before you've written a 20-line proof attempt) and keeps Agda's elaborator working with you rather than against you.

---

## The MCP Tool Loop

### `mcp__agda__load_file`

Call this:
- Before any other tool (registers holes and typechecks)
- After **every** tool that modifies the file (`give`, `refine`, `auto`, `case_split`)
- After any manual file edit

Never call `get_goals` or `give` on stale hole IDs — always reload first if you've changed the file.

### `mcp__agda__get_goals`

Lists all open holes with their IDs. Use this after loading to see what remains. The hole ID is an integer assigned at load time — it changes every reload, so always get fresh IDs after reloading.

### `mcp__agda__get_goal_type` and `mcp__agda__get_context`

- `get_goal_type`: just the type of one hole — cheap, use it often
- `get_context`: the type of the hole plus all variables in scope — heavier, use when you need to know what's available

Prefer `get_goal_type` for orientation; only pull `get_context` when you need to see local bindings.

### `mcp__agda__refine`

Provide a **partial** term with sub-holes. For example, if the goal is `A ≡ C`, refine with `trans ? ?` to split it into two subgoals. Use refine when you know the top-level proof structure but not the details:

```
trans ? ?          -- split an equality chain
cong f ?           -- reduce to proving the argument
sym ?              -- flip direction
begin ? ∎          -- start a ≡-Reasoning block
```

After refining, reload and inspect the new holes.

### `mcp__agda__auto`

Asks Agda to search for a proof automatically. Try this **before** writing anything manual:

- For simple equalities (`refl`, `cong`, straightforward `trans` chains)
- For goals that follow directly from hypotheses in scope
- For `⊥-elim`, absurd patterns, and similar trivial eliminations

If `auto` fails, it fails fast — you lose nothing. If it succeeds, you save a lot of work.

### `mcp__agda__case_split`

Performs pattern matching on a variable. Use when:
- You have a `Fin n`, `Bool`, `Maybe A`, `List A`, or other inductive type in scope
- The proof needs to proceed by cases (e.g., all 10 digit cases)

After case splitting, reload — you'll have one hole per branch.

### `mcp__agda__give`

Provide a **complete** term for a hole. Only use this when you know exactly what the term is. Don't guess — inspect the goal first.

### `mcp__agda__infer_type`

Ask Agda what type an expression has. Useful for checking whether a lemma from the stdlib has the right shape before committing to using it.

### `mcp__agda__search_about` and `mcp__agda__get_module_contents`

- `search_about "term"`: find definitions and lemmas mentioning that term
- `get_module_contents "Data.List.Properties"`: see everything a module exports

Use these when you know roughly what you need but not the exact name.

---

## Strategic Hole Design

### Sketch the whole proof structure first

Write all the lemmas you'll need as signatures with holes:

```agda
lemma-A : ∀ x → P x
lemma-A x = ?

lemma-B : ∀ x → Q x → R x
lemma-B x qx = ?

main-result : ∀ x → S x
main-result x = ?
```

Load once. If any signature is ill-typed, fix it before writing any proof body. This is far cheaper than discovering a type mismatch mid-proof.

### Use `where` blocks with holes

For a proof that needs helper facts, sketch the structure with named holes:

```agda
main-proof : Goal
main-proof = trans step1 step2
  where
    step1 : A ≡ B
    step1 = ?
    step2 : B ≡ C
    step2 = ?
```

Each `where`-hole is a focused subgoal. Fill them in order from simplest to hardest.

### Let `≡-Reasoning` do the bookkeeping

When you have a chain of equalities, use `≡-Reasoning` with holes at each step:

```agda
begin
    lhs
  ≡⟨ ? ⟩   -- fill in the justification later
    intermediate
  ≡⟨ ? ⟩
    rhs
  ∎
```

Load, inspect each hole's goal (it will be a simple single-step equality), then fill with `auto` or `give`.

---

## Using the Stdlib txt Docs

The stdlib documentation is in `/Users/cspollard/Programming/agda-stdlib/doc/txt/`. **Always search these before writing a lemma by hand.**

### Workflow

1. **Identify what you need** — e.g., "I need that `map (f ∘ g) = map f ∘ map g` for lists"
2. **Find the right module** — for list lemmas, check `Data.List.Properties.txt`
3. **Read the type** — confirm it matches your goal exactly (watch for argument order, implicit vs explicit, setoid vs propositional equality)
4. **Import it** and use `mcp__agda__infer_type` to double-check if unsure

### Useful modules to check

| Need | Module |
|------|--------|
| List operations | `Data.List.Properties` |
| Maybe operations | `Data.Maybe.Properties` |
| Nat arithmetic | `Data.Nat.Properties` |
| Fin / digit lemmas | `Data.Fin.Properties`, `Data.Digit.Properties` |
| Right/left inverses, injections | `Function.Bundles`, `Function.Construct.Composition` |
| Propositional equality | `Relation.Binary.PropositionalEquality` |
| Decidable / True | `Relation.Nullary.Decidable` |

### Key lemmas that come up often

```
-- List
ListP.map-∘      : map (g ∘ f) xs ≡ map g (map f xs)
ListP.map-cong   : f ≗ g → map f xs ≡ map g xs
ListP.map-id     : map id xs ≡ xs
ListP.∷-injectiveˡ / ∷-injectiveʳ

-- Maybe
MaybeP.map-∘, map-cong, map-id (same names, different module)

-- Function composition
_↪-∘_ : B ↪ C → A ↪ B → A ↪ C   -- from Function.Construct.Composition

-- Digits
showDigit-injective : showDigit n ≡ showDigit m → n ≡ m
toDigits-injective  : proj₁ (toDigits b n) ≡ proj₁ (toDigits b m) → n ≡ m
charsInBase-injective                                                -- Data.Nat.Show.Properties
```

---

## Incremental Hole Filling Strategy

### Order: easy to hard

1. **`auto` first** — try it on every hole before anything manual
2. **`refine` to decompose** — if `auto` fails, refine into smaller pieces and try `auto` on each
3. **`case_split`** — if the goal depends on a finite type (Fin, Bool, etc.), split and let `auto` handle each branch
4. **Manual `give`** — only when the above fail; by then you've isolated a small, specific problem

### Recognising when `auto` will work

`auto` is likely to succeed when:
- The goal is `refl` (or reduces to it by computation)
- The goal follows immediately from a hypothesis by `cong`, `sym`, or `trans`
- The goal is absurd (the hypotheses are contradictory)

`auto` will struggle with:
- Goals requiring multi-step arithmetic reasoning
- Goals that need a non-obvious intermediate lemma
- Goals involving large inductive structures

### When `refine` beats `give`

Use `refine` (not `give`) whenever you're not 100% certain of the complete term. Refine lets Agda check the partial structure and gives you sub-holes with refined types — which are much easier to fill than the original goal.

Example: goal is `fromDigits (reverse (reverse xs)) ≡ fromDigits xs`

```
-- Don't try to write the full term immediately.
-- Refine with cong:
cong fromDigits ?
-- New hole: reverse (reverse xs) ≡ xs
-- Now auto or give ListP.reverse-involutive xs
```

---

## Avoiding Common Mistakes

**Don't pattern-match `refl` in `mk↪` / `Inverseʳ` proofs.**
`Inverseʳ _≡_ _≡_ f g = ∀ {x y} → y ≡ f x → g y ≡ x`. When `f x` is a complex expression, Agda cannot unify `y` with `f x` by pattern matching. Use `λ eq → trans (cong g eq) (g-f-inverse x)` instead.

**Always give explicit `{base}` arguments to `fromDigits`.**
`fromDigits` has an implicit `{base}` that becomes an unsolved meta when it appears in a polymorphic context. Write `fromDigits {10}` explicitly to pin it.

**Reload after every tool call that changes the file.**
Stale hole IDs silently target the wrong hole. Reload is cheap; debugging a proof that filled the wrong hole is not.

**Check for name conflicts when opening multiple modules.**
`Data.List` and `Data.Maybe` both export `map`. Use qualified names (`Data.List.map`, `Data.Maybe.map`) or selective `using` clauses to avoid ambiguity.

---

## File Organisation Tips

- **One concept per file.** Large files slow down typechecking and make it harder to isolate errors.
- **Keep dependency graphs shallow.** A chain `A → B → C → D` means loading D typechecks everything — a single error anywhere blocks you.
- **`private` for internal lemmas.** Lemmas only needed within a file should be `private` — they won't pollute imports and signal intent clearly.
- **All files get `{-# OPTIONS --safe #-}`.** Prevents accidental use of postulates, `--type-in-type`, and other unsound options.
