# Stage 5A research checkpoint

**Incomplete, publicly inspectable snapshot, 7 December 2026.** This is a branch of the same Lean project and extends the published pre-5A foundation without changing its source files, dependency pins, or default target. It is not a new paper release, the completed Standard Model extension, or an assertion that all 20 Stage 5A acceptance criteria have closed.

## What is here

- **Accepted component, checkpoint 732:** [Original rich receiving transports](../src/SSMOriginalRichReceivingTransports.lean) records conditional receiving images and transports for the specified original queries, answers and continuations. Acceptance applied to that component, not to all of Stage 5A.
- **Later development checkpoint, Source233 / Native347:** [Marked Stage 4 reference](../src/SSMMarkedStage4Reference233.lean) establishes the displayed agreement and first-failure result for the specified histories under the explicit joint Stage 4 licence and associated premises. It does not construct that licence. The historical native run and declaration readback reported zero diagnostics and 2,407 cumulative private declaration checks. That number is neither the number of new Lean modules nor an independent acceptance audit of the full release.
- [Source inventory](source-inventory.json) lists **682 additional Lean source modules**, including the final entry point, with exact SHA-256 hashes. This is the source closure of the selected checkpoint against the existing foundation and pinned Lean dependencies. It does not export other private work, failed variants, build caches, historical binaries, or conversation records.

## Open obligations

The two boundary paths currently have distinct query constructors. No source-issued binding has been constructed that identifies the specified structural query with the exact registered Stage 4 question, retains its execution/ledger tag, and maps its dependent reply with the required evaluation law at the same admitted endpoint. The full receiving embedding, source-comparison functoriality, Eq. (6) and the whole N2 obligation are not asserted closed by this checkpoint.

## Build and audit

Use the same pinned Lean 4.28.0 and dependencies documented in [REPRODUCING.md](../REPRODUCING.md). The released `PreparationPublication` target remains unchanged. The separate opt-in target is:

```sh
python verify.py
lake build Stage5ACheckpoint
lake env lean stage5a/AxiomAudit.lean
```

A direct Lean replay recompiled the exported source for `SSMMarkedStage4Reference233`, `SSMOriginalRichReceivingTransports`, `SSMCustodialMatterActionComposition`, `SSMPhysicalConnectionJetAlgebra`, `SSMPhysicalConnectionJetEquivalence` against retained, SHA-256-checked import objects. The marked-reference theorem reports only `propext`, `Classical.choice`, and `Quot.sound`. The replay is not a clean build of the whole target. The public target is provided for source replay; do not infer a clean full-closure build from the historical object-based checks.

The [rights and dependency notices](../RIGHTS.md) of the existing project still apply. No new repository-wide licence is granted.
