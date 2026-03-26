import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Order.WellFounded

/-!
# Shortest paths: core vocabulary

This file introduces the basic objects used everywhere else:

- a finite vertex type `V` and weights `w : V → V → EReal`
- paths as lists with fixed endpoints (`Path`)
- path weights (`pathWeight`, `wt`)
- cycles and the no-negative-cycles hypothesis (`NoNegCycles`)

The main theorems are proved in later files; this one is the shared foundation.
-/

namespace FloydWarshall

open Classical in
/-!
## Vertices and weights
-/

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.cases false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.emptyLine false
set_option linter.style.openClassical false
set_option linter.style.show false

/-- Number of vertices `|V|`. -/
abbrev nV : ℕ := Fintype.card V

/-!
## Paths

We represent a path from `x` to `y` by a list `vs` together with proofs that
its head is `x` and its last element is `y`. Using `head?` and `getLast?` lets
us avoid carrying an explicit “nonempty” field around.
-/

/-- **Definition 8.3:** A path from `x` to `y` is a sequence v₀,…,v_ℓ with v₀ = x, v_ℓ = y. -/
structure Path (x y : V) where
  vs : List V
  head_eq : vs.head? = some x
  last_eq : vs.getLast? = some y

namespace Path

/-- A path list cannot be empty, because `head?` would then be `none`. -/
lemma nonempty_explicit {x y : V} (π : Path (V := V) x y) : π.vs ≠ [] := by
  intro hvs
  simpa [hvs] using π.head_eq

/-- Path length = number of edges = `vs.length - 1`. -/
def length {x y : V} (π : Path (V := V) x y) : ℕ :=
  π.vs.length - 1

end Path

/-!
## Path weights

`pathWeight w vs` adds up the weights of consecutive edges along `vs`.
Lists of length 0 or 1 have no edges, so the result is `0`.
-/

/-- Weight of a vertex list. -/
def pathWeight (w : V → V → EReal) : List V → EReal
  | [] => 0
  | [_] => 0
  | a :: b :: t => w a b + pathWeight w (b :: t)

/-- **Definition 8.3:** Weight of a path `wt(π)` = sum of edge weights along the path. -/
def wt (w : V → V → EReal) {x y : V} (π : Path (V := V) x y) : EReal :=
  pathWeight (V := V) w π.vs

/-! A few convenient simp lemmas for `pathWeight`. -/

@[simp] lemma pathWeight_nil (w : V → V → EReal) :
    pathWeight (V := V) w [] = 0 := by
  rfl

@[simp] lemma pathWeight_singleton (w : V → V → EReal) (a : V) :
    pathWeight (V := V) w [a] = 0 := by
  rfl

@[simp] lemma pathWeight_pair (w : V → V → EReal) (a b : V) :
    pathWeight (V := V) w [a, b] = w a b := by
  simp [pathWeight]



/-- A (nontrivial) cycle: list has length ≥ 2 and same start/end. -/
def IsCycle (vs : List V) : Prop :=
  vs.length ≥ 2 ∧ vs.head? = vs.getLast?

/-- **Definition 8.2:** No negative cycles — every cycle has nonnegative weight. -/
def NoNegCycles (w : V → V → EReal) : Prop :=
  ∀ vs, IsCycle vs → (0 : EReal) ≤ pathWeight (V := V) w vs

namespace Path

/-- Path from `x` to `π.vs.get i` given by the prefix of `π.vs` up to and including index `i`. -/
def prefixAt {x y : V} (π : Path (V := V) x y) (i : Fin π.vs.length) : Path (V := V) x (π.vs.get i) where
  vs := π.vs.take (i.1 + 1)
  head_eq := by
    rw [List.head?_take, if_neg (Nat.add_one_ne_zero i.1)]
    simpa using π.head_eq
  last_eq := by
    -- `take (i+1)` has last element `l[i]` (as long as `i < length`), which we
    -- express via `getLast?_take` + `Option.or`.
    rw [List.getLast?_take, if_neg (Nat.add_one_ne_zero i.1)]
    -- After the `if`, we get `(π.vs[i]? ).or (π.vs.getLast?)`; the left side is already `some`.
    simpa [List.getElem?_eq_getElem (l := π.vs) i.2, Option.or_assoc, Option.or_none] using
      (rfl : (π.vs[i.1]? : Option V) ∨ (π.vs.getLast? : Option V) = (π.vs.get i |> some))

/-- Path from `π.vs.get i` to `y` given by the suffix of `π.vs` from index `i`. -/
def suffixAt {x y : V} (π : Path (V := V) x y) (i : Fin π.vs.length) : Path (V := V) (π.vs.get i) y where
  vs := π.vs.drop i.1
  head_eq := by
    rw [List.head?_drop, List.getElem?_eq_getElem i.2]; rfl
  last_eq := by
    rw [List.getLast?_drop, if_neg (by
      -- We know `i.1 < π.vs.length`, so `π.vs.length ≤ i.1` is impossible.
      intro hle
      have : i.1 < i.1 := lt_of_lt_of_le i.2 hle
      exact (Nat.lt_irrefl i.1) this)]
    simpa using π.last_eq

end Path

end FloydWarshall
