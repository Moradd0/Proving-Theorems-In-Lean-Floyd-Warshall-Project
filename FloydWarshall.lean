import FloydWarshall.Main

/-!
# FloydWarshall

Library entry point: importing this module pulls in the main development.

## Overview (textbook §8)

We formalize shortest-path basics and the Floyd–Warshall dynamic programming recurrence over a
finite vertex type `V` with weights `w : V → V → EReal`.

At a high level, the development includes:

- **Paths** (`Path x y`): vertex lists with fixed endpoints.
- **Path weights** (`pathWeight`, `wt`): sum of consecutive edge weights.
- **Negative cycles** (`NoNegCycles`): every cycle has nonnegative weight.
- **Path shortening** (Lemma 8.1) and its corollary: every path can be shortened to length `< |V|`
  without increasing weight.
- **Existence of a shortest path** (Theorem 8.1) under standard hypotheses.
- **Floyd–Warshall DP** (Definition 8.4): the recurrence `d` and basic “stabilization” lemmas.
- **Correctness layer** (Theorem 8.2): bounded paths and the main statement `theorem8_2`.

## File map

- `FloydWarshall/Definitions.lean`: core definitions (`Path`, `wt`, cycles, `NoNegCycles`).
- `FloydWarshall/Lemmas.lean`: list/path helper lemmas (join and cycle-removal bookkeeping).
- `FloydWarshall/PathAux.lean`: auxiliary path operations (`prefixAt`, `suffixAt`).
- `FloydWarshall/Shortening.lean`: technical cycle-removal lemma used for path shortening.
- `FloydWarshall/ShortestPath.lean`: shortening results (Lemma 8.1, Corollary 8.1) and Theorem 8.1.
- `FloydWarshall/FloydWarshallDP.lean`: Floyd–Warshall recurrence `d` and its basic properties.
- `FloydWarshall/BoundedPaths.lean`: bounded-path framework used in the correctness proof.
- `FloydWarshall/Main.lean`: Floyd–Warshall correctness (`theorem8_2`).
-/

