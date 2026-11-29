---
name: lean-proof-structure
description: Check a local inference within an existing, source-anchored paper outline and explain the authors’ argument in English.
---

# Check an inference in the paper’s argument

The reader’s outline has already been determined from the paper. Its steps, order, named results and dependencies belong to the authors’ argument. Keep them fixed when choosing a local calculation to check.

## Choose a local inference

Read the supporting passage. Match variables, domains, quantifiers and premises to the actual mathematical objects. An earlier result used here can supply a hypothesis. A numerical test of a general claim or a conversion that only the checker needs stays outside the reading.

For example, if the authors obtain a contradiction by comparing a set’s cardinality with its capacity, the last inequality may admit a local check. The reader still sees their single comparison. Auxiliary facts about integer subtraction, type conversions and tactic prerequisites stay private.

Use the bounded formulation language when it represents that inference faithfully. Include its existing step id, the mathematical scope of the calculation, a typed proposition and one allowed strategy. Omit a check that requires a stronger assumption, assumes its conclusion, or changes the paper’s claim.

## Explain the checked result

Independently inspect each original passage before writing the account. A checked calculation can support an existing inference only when its premises and conclusion match the paper. An unavailable check, failed tactic or unsuitable formal model leaves the paper’s argument intact.

Explain the original inference in the reader’s notation. Introduce symbols when the objects they name first matter. Identify precisely where any cited lemma enters and use its designation in the paper. Report unsupported claims or dependencies in the outline for correction. Keep private calculations, helper lemmas, side conditions introduced by the formalization and checker diagnostics out of the account. Examples and simpler variants requested by the reader belong in the separate discussion.
