# Agda MCP — Ergonomics Feedback

## Summary

The current MCP is functional and the Agda integration is excellent. The main friction is mechanical round-trips: every proof step requires 2–3 tool calls where 1 would suffice. Reducing that overhead would make the workflow significantly more efficient, especially for LLM clients where each tool call has a token cost.

---

## Specific Suggestions

### 1. Return goals from `load_file`

Currently, loading a file and then reading the goal list requires two calls:
```
load_file → "Loaded successfully. 0 open hole(s) found."
get_goals → [list of holes]
```

If `load_file` returned the current goal list inline, this collapses to one call. Every session and every reload would benefit.

### 2. Auto-reload after proof-filling tools

`give`, `refine`, `auto`, and `case_split` all modify the file on disk. After any of these, the caller must immediately call `load_file` again to get fresh hole IDs before doing anything else. This makes the core proof loop:

```
give/refine/auto → (must reload) → load_file → get_goals → next step
```

If these tools returned the post-modification goal list themselves, the mandatory reload disappears:

```
give/refine/auto → updated goal list → next step
```

This is the single highest-impact change — it removes a forced round-trip from every proof step.

### 3. Plain-text goal format

The JSON wrapper around goal output adds noise without useful structure. Agda's own interactive mode uses a compact plain-text format that is easier to scan:

```
Goal 0 [line 42]: A ≡ B
Goal 1 [line 57]: from (to x) ≡ x
```

This is more readable and cheaper than embedding the same information in a JSON string with escape sequences.

### 4. Filtered context in `get_context`

`get_context` currently returns everything in scope, including top-level imports that are rarely relevant to the immediate goal. A two-tier response would be more useful:

- **Default**: local bindings only (lambda-bound, `where`-bound, pattern-match variables)
- **Full**: opt-in flag to include everything currently in scope

Most of the time, only the local context is needed to figure out the next proof step.

---

## Relative Priority

| Change | Impact | Effort (estimated) |
|--------|--------|--------------------|
| Auto-reload after give/refine/auto/case_split | High | Medium |
| Return goals from load_file | High | Low |
| Plain-text goal format | Medium | Low |
| Filtered context | Medium | Medium |
