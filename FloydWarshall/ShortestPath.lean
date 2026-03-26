import FloydWarshall.Shortening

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


open Classical

variable {V : Type} [Fintype V] [DecidableEq V]



/-!
## Theorem 8.1 (existence of a shortest path)

Let `w : V × V → ℝ∞` be a weighted directed graph without negative cycles.
For every `x, y ∈ V`, if there exists at least one path from `x` to `y`, then there is a
**shortest path** from `x` to `y` of length smaller than `|V|`.

**Proof:** Let **Π** be the set of all paths from `x` to `y` whose length is strictly less than `|V|`.
- Π is **finite** (V is finite and path length is bounded).
- Π is **non-empty**: by Corollary 8.1, any path from `x` to `y` has a path in Π with weight ≤ its weight.
The set of weights `{ wt(π) : π ∈ Π }` is therefore a finite non-empty set, so it has a minimum `m`,
attained by some path `π₀ ∈ Π`. Then `π₀` is a shortest path: for any path `π`, Corollary 8.1 gives
`π' ∈ Π` with `wt(π') ≤ wt(π)`, and by minimality `wt(π₀) ≤ wt(π')`, so `wt(π₀) ≤ wt(π)`.
-/

/-- All vertex lists with **edge-length** `< |V|` (list length `k+1` with `k < |V|`). -/
def allListsLenLtNV : Finset (List V) :=
  (Finset.range (nV (V := V))).biUnion (fun k : Nat =>
    (Finset.univ : Finset (Fin (k + 1) → V)).image (fun f => List.ofFn f))

/-- The set **Π** of all paths from `x` to `y` with length `< |V|` (as vertex lists). -/
def PiLists (x y : V) : Finset (List V) :=
  (allListsLenLtNV (V := V)).filter (fun vs => vs.head? = some x ∧ vs.getLast? = some y)

/-- If a list has length `k+1` with `k < |V|`, then it lies in `allListsLenLtNV`. -/
lemma mem_allListsLenLtNV_of_length_eq {vs : List V} {k : Nat}
    (hk : k < nV (V := V)) (hlen : vs.length = k + 1) :
    vs ∈ allListsLenLtNV (V := V) := by
  classical
  refine Finset.mem_biUnion.mpr ⟨k, by simpa [Finset.mem_range] using hk, ?_⟩
  let f : Fin (k + 1) → V := fun i =>
    vs.get ⟨i.1, by simpa [hlen] using i.2⟩
  refine Finset.mem_image.mpr ⟨f, by simp, ?_⟩
  have h0 : List.ofFn (fun i : Fin vs.length => vs.get i) = vs := by simpa using List.ofFn_get vs
  simpa [f, hlen] using h0

/-- If `π.length < |V|`, then `π.vs ∈ PiLists x y`. -/
lemma Path.mem_PiLists_of_length_lt {x y : V} (w : V → V → EReal)
    (π : Path (V := V) x y) (hlen : π.length < nV (V := V)) :
    π.vs ∈ PiLists (V := V) x y := by
  classical
  have hne : π.vs ≠ [] := Path.nonempty_explicit (π := π)
  have hpos : 1 ≤ π.vs.length := Nat.succ_le_iff.mpr (List.length_pos_of_ne_nil hne)
  let k := π.vs.length - 1
  have hk_lt : k < nV (V := V) := by
    unfold k
    unfold Path.length at hlen
    simpa using hlen
  have hlen_eq : π.vs.length = k + 1 := by
    unfold k
    simpa [Nat.sub_add_cancel hpos]
  have hmem_all : π.vs ∈ allListsLenLtNV (V := V) :=
    mem_allListsLenLtNV_of_length_eq (V := V) hk_lt hlen_eq
  refine Finset.mem_filter.mpr ⟨hmem_all, ⟨π.head_eq, π.last_eq⟩⟩

/--
**Theorem 8.1:** For every `x, y ∈ V`, if there is some path from `x` to `y` and the graph has no
negative cycles, then there exists a shortest path from `x` to `y` of length smaller than `|V|`.

(If no path exists, distance is `+∞`; we do not claim a minimizer in that case.)
-/
theorem theorem8_1
  (w : V → V → EReal)
  (hnc : NoNegCycles (V := V) w)
  (x y : V)
  (hxy : Nonempty (Path (V := V) x y)) :
  ∃ π0 : Path (V := V) x y,
    π0.length < nV (V := V) ∧
    ∀ π : Path (V := V) x y, wt (V := V) w π0 ≤ wt (V := V) w π := by
  classical

  let π_init := Nonempty.some hxy
  have hex := shorten_corollary (V := V) (w := w) hnc (π := π_init)
  let πb := Classical.choose hex
  have h_spec := Classical.choose_spec hex
  have hlenb := h_spec.1
  have hwtb := h_spec.2

  have hPine : (PiLists (V := V) x y).Nonempty :=
    ⟨πb.vs, Path.mem_PiLists_of_length_lt (V := V) (w := w) πb hlenb⟩

  -- Step 3: Consider the set of weights of PiLists and take its minimum.
  let W : Finset EReal := (PiLists (V := V) x y).image (fun vs => pathWeight (V := V) w vs)
  have hWne : W.Nonempty :=
    (Finset.Nonempty.image (f := fun vs => pathWeight (V := V) w vs) hPine)
  let m : EReal := W.min' hWne
  have hm_mem : m ∈ W := Finset.min'_mem _ hWne

  obtain ⟨vs0, hvs0Pi, hvs0m⟩ := Finset.mem_image.mp hm_mem

  have hx0 : vs0.head? = some x := (Finset.mem_filter.mp hvs0Pi).2.1
  have hy0 : vs0.getLast? = some y := (Finset.mem_filter.mp hvs0Pi).2.2
  let π0 : Path (V := V) x y := ⟨vs0, hx0, hy0⟩

  have hlen0 : π0.length < nV (V := V) := by
    have hvs0_all : vs0 ∈ allListsLenLtNV (V := V) := (Finset.mem_filter.mp hvs0Pi).1
    obtain ⟨k, hk_range, hk_mem⟩ := Finset.mem_biUnion.mp hvs0_all
    have hk : k < nV (V := V) := by simpa [Finset.mem_range] using hk_range
    obtain ⟨f, -, hvs0_eq⟩ := Finset.mem_image.mp hk_mem
    unfold Path.length
    have : π0.vs = vs0 := rfl
    rw [this, ← hvs0_eq, List.length_ofFn]
    exact hk

  have hmin_allow : ∀ vs, vs ∈ PiLists (V := V) x y →
      pathWeight (V := V) w vs0 ≤ pathWeight (V := V) w vs := by
    intros vs hvs
    have : pathWeight (V := V) w vs0 = m := hvs0m
    rw [this]
    exact Finset.min'_le W (pathWeight (V := V) w vs) (Finset.mem_image.mpr ⟨vs, hvs, rfl⟩)

  refine ⟨π0, hlen0, fun π => ?_⟩
  have hex' := shorten_corollary (V := V) (w := w) hnc (π := π)
  let π' := Classical.choose hex'
  have h_spec' := Classical.choose_spec hex'
  have hlen' := h_spec'.1
  have hwt' := h_spec'.2
  have hπ'mem : π'.vs ∈ PiLists (V := V) x y :=
    Path.mem_PiLists_of_length_lt (V := V) (w := w) π' hlen'
  have h0_le' : wt (V := V) w π0 ≤ wt (V := V) w π' :=
    by simpa [wt, π0] using hmin_allow π'.vs hπ'mem
  exact le_trans h0_le' hwt'


end FloydWarshall
