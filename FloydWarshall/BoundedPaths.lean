import FloydWarshall.FloydWarshallDP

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
## Theorem 8.2 (Floyd–Warshall correctness)

For every `x, y ∈ V`, the distance `d(nV, x, y)` is the minimum weight of a path from `x` to `y`.

The textbook proof is by induction on `r ≤ n`: `d(r, x, y)` equals the minimum weight of an
**r-bounded path** (intermediate vertices in `{v₀, …, v_{r-1}}`). We formalize r-bounded paths
and the inductive step below.
-/

/-- The set of the first `r` vertices in the canonical enumeration (for `r ≤ nV`). -/
noncomputable def firstVertices (r : ℕ) (hr : r ≤ nV (V := V)) : Finset V :=
  (Finset.univ : Finset (Fin r)).image (fun i : Fin r =>
    vertexAt (V := V) ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)

lemma firstVertices_zero (hr : 0 ≤ nV (V := V)) :
    firstVertices (V := V) 0 hr = ∅ := by
  simp only [firstVertices]
  rw [Finset.univ_eq_empty]
  exact Finset.image_empty _

/-- Taking the first `nV` vertices gives all vertices. -/
lemma firstVertices_nV : firstVertices (V := V) (nV (V := V)) (Nat.le_refl _) = Finset.univ := by
  ext v
  simp only [firstVertices, Finset.mem_image, Finset.mem_univ]
  constructor
  · intro _; exact trivial
  · intro _; use (Fintype.equivFin V) v; simp [vertexAt]

/-- The vertex at index `r` is in `firstVertices (r+1)`. -/
lemma vertexAt_mem_firstVertices_succ (r : ℕ) (hr : r < nV (V := V)) :
    vertexAt (V := V) ⟨r, hr⟩ ∈ firstVertices (V := V) (r + 1) (Nat.succ_le_of_lt hr) := by
  simp only [firstVertices, Finset.mem_image, Finset.mem_univ, vertexAt]
  exact ⟨⟨r, Nat.lt_succ_self r⟩, trivial, congr_arg (Fintype.equivFin V).symm (Fin.ext rfl)⟩

/-- `firstVertices r ⊆ firstVertices r'` when `r ≤ r' ≤ nV`. -/
lemma firstVertices_monotone (r r' : ℕ) (hr : r ≤ nV (V := V)) (hr' : r' ≤ nV (V := V)) (h : r ≤ r') :
    firstVertices (V := V) r hr ⊆ firstVertices (V := V) r' hr' := by
  intro v hv
  simp only [firstVertices, Finset.mem_image] at hv ⊢
  obtain ⟨i, _, heq⟩ := hv
  exact ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩, Finset.mem_univ _, (congr_arg (Fintype.equivFin V).symm (Fin.ext rfl)).trans heq⟩

/-- A path is **r-bounded** iff all its intermediate vertices lie in `firstVertices r`. -/
def Path.Bounded (r : ℕ) (hr : r ≤ nV (V := V)) {x y : V} (π : Path (V := V) x y) : Prop :=
  ∀ (i : Fin π.vs.length), 0 < i.val → i.val + 1 < π.vs.length →
    π.vs.get i ∈ firstVertices (V := V) r hr

/-- Vertex `v` is an **intermediate** vertex of path `π` if it appears at some internal index. -/
def Path.HasIntermediate {x y : V} (π : Path (V := V) x y) (v : V) : Prop :=
  ∃ (i : Fin π.vs.length), 0 < i.1 ∧ i.1 + 1 < π.vs.length ∧ π.vs.get i = v


/-- If π is (r+1)-bounded and v (the new vertex at step r) is not an intermediate of π, then π is r-bounded. -/
lemma Path.bounded_of_succ_bounded_of_no_new (r : ℕ) (hr : r < nV (V := V)) {x y : V}
    (π : Path (V := V) x y) (hB : Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) π)
    (hno : ¬ Path.HasIntermediate (V := V) π (vertexAt (V := V) ⟨r, hr⟩)) :
    Path.Bounded (V := V) r (Nat.le_of_lt hr) π := by
  intro i hi_pos hi_lt
  have := hB i hi_pos hi_lt
  simp only [firstVertices, Finset.mem_image, Finset.mem_univ] at this ⊢
  obtain ⟨j, _, heq⟩ := this
  have hj_lt_r : j.1 < r := by
    by_contra h
    push_neg at h
    have heq' : j.1 = r := Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) h
    apply hno
    exact ⟨i, hi_pos, hi_lt, heq.symm.trans (congr_arg (vertexAt (V := V)) (Fin.ext heq'))⟩
  use ⟨j.1, Nat.lt_of_lt_of_le hj_lt_r (Nat.le_refl r)⟩, trivial, (congr_arg (vertexAt (V := V)) (Fin.ext rfl)).trans heq

/-- Joining two r-bounded paths at a vertex in `firstVertices (r+1)` gives an (r+1)-bounded path. -/
lemma Path.join_bounded (r : ℕ) (hr : r < nV (V := V)) (x v y : V)
    (π₁ : Path (V := V) x v) (π₂ : Path (V := V) v y)
    (hπ₁ : Path.Bounded (V := V) r (Nat.le_of_lt hr) π₁)
    (hπ₂ : Path.Bounded (V := V) r (Nat.le_of_lt hr) π₂)
    (hv : v ∈ firstVertices (V := V) (r + 1) (Nat.succ_le_of_lt hr)) :
    Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) (Path.join π₁ π₂) := by
  intro i hi_pos hi_lt
  have hvs : (Path.join π₁ π₂).vs = π₁.vs ++ π₂.vs.tail := by rw [Path.join_vs, joinLists]
  rw [List.get_of_eq (Path.join π₁ π₂).vs (π₁.vs ++ π₂.vs.tail) hvs i]
  set j := Fin.cast (congr_arg List.length hvs) i
  have hj_val : j.1 = i.1 := by simp [j]
  by_cases hi : j.1 < π₁.vs.length
  · rw [List.get_append_left (l₁ := π₁.vs) (l₂ := π₂.vs.tail) ⟨j.1, hi⟩ j.2]
    by_cases hi' : j.1 + 1 < π₁.vs.length
    · exact firstVertices_monotone r (r + 1) (Nat.le_of_lt hr) (Nat.succ_le_of_lt hr) (Nat.le_succ r)
        (hπ₁ ⟨j.1, hi⟩ (hj_val ▸ hi_pos) hi')
    · push_neg at hi'
      have heq : j.1 = π₁.vs.length - 1 := by omega
      have hsub : π₁.vs.length - 1 < π₁.vs.length := Nat.sub_lt (Nat.zero_lt_of_lt hi) (by omega)
      have hidx : ⟨j.1, hi⟩ = (⟨π₁.vs.length - 1, hsub⟩ : Fin π₁.vs.length) := Fin.ext heq
      have hlast : π₁.vs.get ⟨j.1, hi⟩ = v := by
        have hpos : 0 < π₁.vs.length := List.length_pos_of_ne_nil (Path.nonempty_explicit π₁)
        have hk'' : π₁.vs.length - 1 < π₁.vs.length := Nat.sub_lt hpos (by omega)
        have := getLast?_take_succ_get (xs := π₁.vs) (k := π₁.vs.length - 1) (hk := hk'')
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_of_lt hpos)] at this
        have htake : List.take π₁.vs.length π₁.vs = π₁.vs := by simp only [List.take_length]
        rw [htake] at this
        have hget := Option.some_inj.mp (this.symm.trans π₁.last_eq)
        rw [hidx]; exact (congr_arg π₁.vs.get (Fin.ext rfl)).trans hget
      rw [hlast]; exact hv
  · push_neg at hi
    have hlen_sub : π₁.vs.length ≤ j.1 := hi
    have hlen_append : (π₁.vs ++ π₂.vs.tail).length = π₁.vs.length + π₂.vs.tail.length := by
      simp only [List.length_append]
    have hlen_idx : j.1 - π₁.vs.length < π₂.vs.tail.length := by omega
    rw [List.get_append_right (l₁ := π₁.vs) (l₂ := π₂.vs.tail) j hlen_sub hlen_idx]
    have htail_eq : π₂.vs.tail = π₂.vs.drop 1 := by cases π₂.vs with | nil => rfl | cons _ _ => rfl
    have hlen_tail : π₂.vs.tail.length = (π₂.vs.drop 1).length := congr_arg List.length htail_eq
    have hlen_idx' : j.1 - π₁.vs.length < (π₂.vs.drop 1).length := hlen_tail.symm ▸ hlen_idx
    have hdrop := List.get_drop π₂.vs 1 ⟨j.1 - π₁.vs.length, hlen_idx'⟩
    have hpos₂ : 1 ≤ π₂.vs.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil (Path.nonempty_explicit π₂))
    have hdrop_len : (π₂.vs.drop 1).length = π₂.vs.length - 1 := by
      simp only [List.length_drop]
    have htail_len : π₂.vs.tail.length = π₂.vs.length - 1 := by rw [htail_eq, hdrop_len]
    have hk : j.1 - π₁.vs.length + 1 < π₂.vs.length := by omega
    set n := j.1 - π₁.vs.length
    have heq_get : π₂.vs.tail.get ⟨n, hlen_idx⟩ = (π₂.vs.drop 1).get ⟨n, hlen_idx'⟩ :=
      (List.get_of_eq π₂.vs.tail (π₂.vs.drop 1) htail_eq ⟨n, hlen_idx⟩).trans
        (List.get_congr_fin (π₂.vs.drop 1) (Fin.cast (congr_arg List.length htail_eq) ⟨n, hlen_idx⟩) ⟨n, hlen_idx'⟩ rfl)
    rw [heq_get, hdrop]
    have hk2 : (j.1 - π₁.vs.length + 1) + 1 < π₂.vs.length := by
      have hlen_eq : (π₁.join π₂).vs.length = π₁.vs.length + (π₂.vs.length - 1) := by
        rw [hvs, hlen_append, htail_len]
      have hlt := hj_val.symm ▸ hi_lt; rw [hlen_eq] at hlt; omega
    convert firstVertices_monotone r (r + 1) (Nat.le_of_lt hr) (Nat.succ_le_of_lt hr) (Nat.le_succ r)
        (hπ₂ ⟨n + 1, hk⟩ (Nat.succ_pos _) hk2) using 2


end FloydWarshall
