# Agda MCP — Ergonomics Feedback

## Summary

The MCP is functional and the Agda integration is excellent. This document records
ergonomics feedback based on real proof sessions, including observations from testing
the updated server. Items are ordered by impact.

---

## What's Working Well

- **`give` on failure leaves the file unmodified** and returns `Current goals (unchanged)` — exactly right. The label makes it unambiguous that no write occurred, and the hole list is immediately usable for the next attempt.
- **`give` on success auto-reloads** and returns "No open goals" — eliminates the mandatory reload step from the success path.
- **`load_file` returns goals inline** — one fewer call per reload.

---

## Remaining Issues

### 1. Goal types missing from `get_goals` and `load_file` responses

The most important missing piece. The current output looks like:

```
Goal ? [line ?]: {'id': 0, 'range': [{'end': {'col': 18, 'line': 9, ...}, 'start': ...}]}
```

The goal *type* is absent — you have to call `get_goal_type` separately to learn what
needs to be proved. The response should be plain text showing the type:

```
Goal 0 [line 9]: 6 ≡ 6
```

Without the type, the inline goal list in `load_file` / `get_goals` responses saves a
round-trip but doesn't save the `get_goal_type` call that immediately follows, so the
net gain is zero.

### 2. Output is still JSON-ish, not plain text

Responses contain raw Python `dict` reprs embedded in strings, highlighting payloads,
status structs, and other internal noise. For example, a successful `give` returns:

```
[Give] giveResult={'str': 'refl'}

[Status] {'kind': 'Status', 'status': {'checked': False, ...}}

[AllGoalsWarnings] {'errors': [], 'invisibleGoals': [], ...}

[Holes] 0 interaction point(s):

Remaining goals:
No open goals.
```

Only the last two lines are useful. The ideal success response is just:

```
No open goals.
```

And on failure:

```
Error: 7 != 6 of type ℕ
Current goals (unchanged):
Goal 0 [line 9]: 6 ≡ 6
```

### 3. Parameter naming inconsistency

Tools use different names for the same concept:

- `auto` and `give` require `interaction_id`, but `get_goals` output labels holes as
  `id` inside a dict — it's not obvious these are the same thing
- `give` takes `expression`, but `give_action` is a natural guess based on the tool name

All tools that accept a hole reference should use the same parameter name (suggest
`interaction_id` throughout), and `get_goals` output should label it identically.

### 4. `auto` parameter name mismatch

Passing `hole_id` to `auto` (a natural guess) causes a pydantic validation error
rather than a helpful message. Either accept both names or return a clear error:
`unknown parameter 'hole_id'; did you mean 'interaction_id'?`

---

## Priority Table

| Item | Impact | Status |
|------|--------|--------|
| Goal types in `get_goals` / `load_file` output | High | Not yet done |
| Plain-text output (strip internal noise) | Medium | Not yet done |
| Parameter naming consistency | Medium | Not yet done |
| `auto` parameter error message | Low | Not yet done |
| Auto-reload after `give`/`refine`/`auto`/`case_split` | High | **Done** |
| `load_file` returns goals inline | High | **Done** |
| File unmodified on `give` failure, `Current goals (unchanged)` label | Critical | **Done** |

---

## Note for Documentation

`AgdaSkills.md` should be kept in sync with whatever behaviour the server actually
implements, so LLMs using the MCP get accurate instructions.
