import FloydWarshall.ShortestPath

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
namespace FloydWarshall

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical

/-!
## Definition 8.4 (Floyd–Warshall matrices)

The Floyd–Warshall algorithm computes shortest path weights by iteratively allowing one more
vertex as an intermediate. We fix an enumeration of `V` as `v₀, …, v_{n-1}` (via `Fintype.equivFin`).
Then `d(l, x, y)` is the minimum weight of a path from `x` to `y` using only vertices
`{v₀, …, v_{l-1}}` as intermediates (and no intermediates when `l = 0`).

- **Base case** `d(0, x, y)`: no intermediates; equals `w(x, y)` if `x ≠ y`, and `0` if `x = y`.
- **Step** `d(l+1, x, y) = min(d(l, x, y), d(l, x, v_l) + d(l, v_l, y))` when `l < nV`,
  otherwise `d(l+1, x, y) = d(l, x, y)` (so `d(l, ·, ·)` stabilizes for `l ≥ nV`).
-/

/-- The k-th vertex in the canonical enumeration of `V` (for `k : Fin (Fintype.card V)`). -/
noncomputable def vertexAt (k : Fin (Fintype.card V)) : V :=
  (Fintype.equivFin V).symm k

/-- **Definition 8.4:** Floyd–Warshall recurrence. `d w l x y` is the minimum weight of a path
    from `x` to `y` using only the first `l` vertices (in the canonical enumeration) as
    intermediates. For `l = 0`, no intermediates; for `l ≥ nV`, same as `d w nV x y`. -/
noncomputable def d (w : V → V → EReal) (l : ℕ) (x y : V) : EReal :=
  (Nat.rec (motive := fun _ => V → V → EReal)
    (fun x y => if x = y then 0 else w x y)
    (fun l' prev x y =>
      if h : l' < nV then
        let v := vertexAt ⟨l', h⟩
        min (prev x y) (prev x v + prev v y)
      else
        prev x y)
    l) x y

/-!
# §8.1 Floyd–Warshall DP (Definition 8.4)

This file already formalizes shortest-path basics through Theorem 8.1.

In §8.1, the textbook defines the Floyd–Warshall dynamic programming values `d(r,x,y)`
by the recurrence (Definition 8.4). Here we record the fully proved "DP engine" lemmas
for your definition `d`:

* Base: `d w 0 x y = if x=y then 0 else w x y`.
* Step (active): if `l < |V|` then
    `d w (l+1) x y = min (d w l x y) (d w l x v + d w l v y)` with `v = vertexAt ⟨l,hl⟩`.
* Step (stable): if `l ≥ |V|` then `d w (l+1) = d w l`.
* Hence for all `l ≥ |V|`, `d w l = d w |V|`.

This matches Definition 8.4 exactly and is the starting point for the correctness proof
that `d w |V|` computes shortest-path weights.
-/

/-- Base case of Floyd–Warshall DP (Definition 8.4). -/
@[simp] lemma d_zero (w : V → V → EReal) (x y : V) :
    d (V := V) w 0 x y = (if x = y then 0 else w x y) := by
  simp [d]

/-- One-step recurrence, in the active region `l < nV` (Definition 8.4). -/
lemma d_succ_lt (w : V → V → EReal) (l : ℕ) (hl : l < nV (V := V)) (x y : V) :
    d (V := V) w (l + 1) x y
      = min (d (V := V) w l x y)
            (d (V := V) w l x (vertexAt (V := V) ⟨l, hl⟩)
              + d (V := V) w l (vertexAt (V := V) ⟨l, hl⟩) y) := by
  unfold d
  simp only [hl]
  rfl

/-- One-step recurrence, in the stable region `¬ l < nV`. -/
lemma d_succ_ge (w : V → V → EReal) (l : ℕ) (hl : ¬ l < nV (V := V)) (x y : V) :
    d (V := V) w (l + 1) x y = d (V := V) w l x y := by
  unfold d
  simp only
  rw [dif_neg hl]

/-- `d` stabilizes once `l ≥ nV`. -/
lemma d_stabilizes (w : V → V → EReal) (l : ℕ) (hl : nV (V := V) ≤ l) (x y : V) :
    d (V := V) w (l + 1) x y = d (V := V) w l x y := by
  have : ¬ l < nV (V := V) := Nat.not_lt_of_ge hl
  simpa using d_succ_ge (V := V) (w := w) (l := l) this x y

/-- For all `l ≥ nV`, `d w l x y = d w nV x y`. -/
theorem d_eq_of_ge (w : V → V → EReal) (l : ℕ) (hl : nV (V := V) ≤ l) (x y : V) :
    d (V := V) w l x y = d (V := V) w (nV (V := V)) x y := by
  set k := l - nV (V := V) with hk
  have hl_eq : l = nV (V := V) + k :=
    (Nat.sub_add_cancel hl).symm.trans (Nat.add_comm (l - nV (V := V)) (nV (V := V)))
  rw [hl_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    have hge : nV (V := V) ≤ nV (V := V) + k := Nat.le_add_right _ _
    calc
      d (V := V) w (nV (V := V) + (k + 1)) x y
        = d (V := V) w ((nV (V := V) + k) + 1) x y := by simp only [Nat.add_assoc]
      _ = d (V := V) w (nV (V := V) + k) x y :=
        d_succ_ge (V := V) (w := w) (l := nV (V := V) + k)
          (Nat.not_lt_of_ge hge) x y
      _ = d (V := V) w (nV (V := V)) x y := ih

end FloydWarshall
