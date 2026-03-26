# Floyd–Warshall (Lean 4)

This project contains a formalization of shortest paths and the Floyd–Warshall dynamic programming
recurrence in Lean 4 (Mathlib).

The main definitions and results are spread across several files:

- The basic definitions are found in `FloydWarshall/Definitions.lean`:
  - `Path`, `Path.length`
  - `pathWeight`, `wt`
  - cycles (`IsCycle`) and `NoNegCycles`
  - path slicing (`Path.prefixAt`, `Path.suffixAt`)

- Supporting list/path lemmas are found in `FloydWarshall/Lemmas.lean`:
  - list join operation `joinLists`
  - additivity lemma `pathWeight_join`
  - cycle-removal decomposition `pathWeight_removeCycle_decomp`


- Lemma 8.1 (path shortening) is found in `FloydWarshall/Shortening.lean` under the name `shorten`.

- Corollary 8.1 (shortening to length `< |V|`) is found in `FloydWarshall/Shortening.lean` under the name
  `shorten_corollary`.

- Theorem 8.1 (existence of a shortest path) is found in `FloydWarshall/ShortestPath.lean` under the name
  `theorem8_1`.

- Floyd–Warshall DP (Definition 8.4) is defined in `FloydWarshall/FloydWarshallDP.lean`:
  - recurrence `d`
  - basic lemmas `d_zero`, `d_succ_lt`, `d_succ_ge`, `d_stabilizes`, `d_eq_of_ge`


- The bounded-path framework used for the correctness proof is developed in  
  `FloydWarshall/BoundedPaths.lean`
  
- Theorem 8.2 (Floyd–Warshall correctness) is found in `FloydWarshall/Main.lean` under the name `theorem8_2`.

## Building

```bash
lake update
lake build
```

## Entry point

The library entrypoint is `FloydWarshall.lean` (imports `FloydWarshall.Main`).
