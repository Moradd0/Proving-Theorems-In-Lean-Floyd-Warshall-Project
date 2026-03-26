import FloydWarshall.BoundedPaths
/-!
# Floyd–Warshall correctness layer

This file proves the bounded-path formulation used to justify the Floyd–Warshall recurrence.
Concretely, it introduces:

- `firstVertices r`: the first `r` vertices of the canonical enumeration of `V`,
- `Path.Bounded r`: paths whose intermediate vertices lie in `firstVertices r`,

and uses these notions to derive the main correctness statement `theorem8_2`.

The definitions of paths and weights, as well as the existence of shortest paths, are developed in
`FloydWarshall/Definitions.lean` and `FloydWarshall/ShortestPath.lean`.
-/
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
The remaining work in this file is the DP lower-bound proof: showing that every bounded path
has weight at least `d`, and then extracting the usual “minimum is attained” statement.
-/

/-- The successor-step inequality: for any `(r+1)`-bounded path π, `d (r+1) x y ≤ wt π`.

This lemma assumes as a hypothesis the induction statement for level `r` (`IHr`),
so it does not depend recursively on `d_min_of_bounded`. -/
lemma d_min_of_bounded_succ
    (w : V → V → EReal) (hnc : NoNegCycles (V := V) w) (r : ℕ)
    (hr : r < nV (V := V))
    (IHr :
      ∀ {x y : V} (π : Path (V := V) x y),
        Path.Bounded (V := V) r (Nat.le_of_lt hr) π →
        d (V := V) w r x y ≤ wt (V := V) w π)
    (x y : V) (π : Path (V := V) x y)
    (hπ : Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) π) :
  d (V := V) w (r + 1) x y ≤ wt (V := V) w π :=
by
  classical
  let v : V := vertexAt (V := V) ⟨r, hr⟩

  have hrec :
      d (V := V) w (r + 1) x y
        = min (d (V := V) w r x y) (d (V := V) w r x v + d (V := V) w r v y) := by
    simpa [v] using d_succ_lt (V := V) (w := w) (l := r) hr x y

  refine (Nat.strong_induction_on π.vs.length (p := fun L' =>
    ∀ (π' : Path (V := V) x y),
      π'.vs.length = L' →
      Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) π' →
      d (V := V) w (r + 1) x y ≤ wt (V := V) w π') (fun L' IH => ?_)) π rfl hπ
  intros π' hL hB
  by_cases hno : ¬ Path.HasIntermediate (V := V) π' v
  · have hBr : Path.Bounded (V := V) r (Nat.le_of_lt hr) π' :=
      Path.bounded_of_succ_bounded_of_no_new (V := V) r hr π' hB (by simpa [v] using hno)
    have hle : d (V := V) w r x y ≤ wt (V := V) w π' :=
      IHr π' hBr
    have : d (V := V) w (r + 1) x y ≤ d (V := V) w r x y := by
      rw [hrec]
      exact min_le_left _ _
    exact le_trans this hle

  push_neg at hno
  rcases hno with ⟨k, hkpos, hklt, hkv⟩

  let S : Finset (Fin π'.vs.length) :=
    (Finset.univ : Finset (Fin π'.vs.length)).filter
      (fun i => 0 < i.1 ∧ i.1 + 1 < π'.vs.length ∧ π'.vs.get i = v)

  have hS_nonempty : S.Nonempty := by
    refine ⟨k, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hkpos, hklt]
    exact hkv

  let i : Fin π'.vs.length := S.min' hS_nonempty
  let j : Fin π'.vs.length := S.max' hS_nonempty

  have hi_mem : i ∈ S := Finset.min'_mem _ _
  have hj_mem : j ∈ S := Finset.max'_mem _ _

  have hi_int : 0 < i.1 ∧ i.1 + 1 < π'.vs.length ∧ π'.vs.get i = v := by
    simpa [S] using (Finset.mem_filter.mp hi_mem).2
  have hj_int : 0 < j.1 ∧ j.1 + 1 < π'.vs.length ∧ π'.vs.get j = v := by
    simpa [S] using (Finset.mem_filter.mp hj_mem).2

  by_cases hij_eq : i = j
  · have hi_pos : 0 < i.1 := hi_int.1
    have hi_lt  : i.1 + 1 < π'.vs.length := hi_int.2.1
    have hi_eqv : π'.vs.get i = v := hi_int.2.2

    let π₁ : Path (V := V) x (π'.vs.get i) := Path.prefixAt (V := V) π' i
    let π₂ : Path (V := V) (π'.vs.get i) y := Path.suffixAt (V := V) π' i

    have hB₁_succ : Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) π₁ := by
      intro t htpos htlt
      have hle : t.1 < π'.vs.length := by
        have : t.1 < (π'.vs.take (i.1 + 1)).length := t.2
        have hle' : i.1 + 1 ≤ π'.vs.length := Nat.succ_le_of_lt i.2
        have hlen : (π'.vs.take (i.1 + 1)).length = i.1 + 1 := by
          simpa [List.length_take, Nat.min_eq_left hle']
        have : t.1 < i.1 + 1 := by simpa [hlen] using this
        exact Nat.lt_of_lt_of_le this (Nat.succ_le_of_lt i.2)
      have heq : π₁.vs.get t = π'.vs.get ⟨t.1, hle⟩ := by
        simp only [π₁, Path.prefixAt]
        rw [List.get_take π'.vs (i.1 + 1) t]
      rw [heq]
      exact hB ⟨t.1, hle⟩ htpos (by
        have : t.1 + 1 < (π'.vs.take (i.1 + 1)).length := htlt
        have hle' : i.1 + 1 ≤ π'.vs.length := Nat.succ_le_of_lt i.2
        have hlen : (π'.vs.take (i.1 + 1)).length = i.1 + 1 := by
          simp only [List.length_take, Nat.min_eq_left hle']
        have : t.1 + 1 < i.1 + 1 := by simpa [hlen] using this
        exact lt_of_lt_of_le this (Nat.succ_le_of_lt i.2))

    have hB₂_succ : Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) π₂ := by
      intro t htpos htlt
      let t' : Fin π'.vs.length := ⟨i.1 + t.1, by
        have : t.1 < (π'.vs.drop i.1).length := t.2
        have h := lt_length_of_lt_length_drop (xs := π'.vs) (n := i.1) (k := t.1) this
        simpa [List.length_drop, Nat.add_comm] using h
      ⟩
      have htpos' : 0 < t'.1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.add_le_add (Nat.zero_le i.1) (Nat.succ_le_of_lt htpos))
      have htlt'  : t'.1 + 1 < π'.vs.length := by
        have : t.1 + 1 < (π'.vs.drop i.1).length := htlt
        simp only [List.length_drop] at this
        have h := Nat.add_lt_add_right this i.1
        rw [Nat.sub_add_cancel (Nat.le_of_lt i.2)] at h
        simp only [t']
        have heq : (t.1 + 1) + i.1 = (i.1 + t.1) + 1 := by ac_rfl
        rwa [← heq]
      simpa [π₂, Path.suffixAt] using hB t' htpos' htlt'

    have hno₁ : ¬ Path.HasIntermediate (V := V) π₁ v := by
      intro hv
      rcases hv with ⟨t, htpos, htlt, htv⟩
      have ht_le : t.1 < i.1 := by
        have : t.1 + 1 < (π'.vs.take (i.1 + 1)).length := htlt
        have hle' : i.1 + 1 ≤ π'.vs.length := Nat.succ_le_of_lt i.2
        have hlen : (π'.vs.take (i.1 + 1)).length = i.1 + 1 := by
          simpa [List.length_take, Nat.min_eq_left hle']
        have : t.1 + 1 < i.1 + 1 := by simpa [hlen] using this
        exact Nat.succ_lt_succ_iff.mp this
      have ht_in : (⟨t.1, lt_trans ht_le i.2⟩ : Fin π'.vs.length) ∈ S := by
        simp [S, htpos, (lt_of_lt_of_le (Nat.succ_lt_succ_iff.mpr ht_le) (Nat.succ_le_of_lt i.2)), (by
          simpa [π₁, Path.prefixAt] using htv)]
      have := Finset.min'_le S (⟨t.1, lt_trans ht_le i.2⟩) ht_in
      exact (Nat.not_lt_of_ge this) ht_le

    have hno₂ : ¬ Path.HasIntermediate (V := V) π₂ v := by
      intro hv
      rcases hv with ⟨t, htpos, htlt, htv⟩
      have ht_in : (⟨t.1 + i.1, by
        have : t.1 < (π'.vs.drop i.1).length := t.2
        simpa [List.length_drop] using (lt_length_of_lt_length_drop (xs := π'.vs) (n := i.1) (k := t.1) this)
      ⟩ : Fin π'.vs.length) ∈ S := by
        have htpos' : 0 < t.1 + i.1 := by omega
        have htlt' : t.1 + i.1 + 1 < π'.vs.length := by
          have : t.1 + 1 < (π'.vs.drop i.1).length := htlt
          simp [List.length_drop] at this
          omega
        have hget' : π'.vs.get ⟨t.1 + i.1, by
          have : t.1 < (π'.vs.drop i.1).length := t.2
          simpa [List.length_drop] using (lt_length_of_lt_length_drop (xs := π'.vs) (n := i.1) (k := t.1) this)
        ⟩ = v := by
          have hk' : t.1 < (π'.vs.drop i.1).length := t.2
          have hshift := get_drop_add (xs := π'.vs) (n := i.1) (k := t.1) hk'
          have : (π'.vs.drop i.1).get ⟨t.1, hk'⟩ = v := by
            simpa [π₂, Path.suffixAt] using htv
          exact Eq.trans hshift.symm this
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨htpos', ⟨htlt', hget'⟩⟩⟩
      have hj_le := Finset.le_max' S (⟨t.1 + i.1, by
        have : t.1 < (π'.vs.drop i.1).length := t.2
        simpa [List.length_drop] using (lt_length_of_lt_length_drop (xs := π'.vs) (n := i.1) (k := t.1) this)
      ⟩) ht_in
      have : i.1 < (t.1 + i.1) := by omega
      exact (Nat.not_lt_of_ge hj_le) (by simpa only [hij_eq])

    have hB₁ : Path.Bounded (V := V) r (Nat.le_of_lt hr) π₁ :=
      Path.bounded_of_succ_bounded_of_no_new (V := V) r hr π₁ hB₁_succ hno₁
    have hB₂ : Path.Bounded (V := V) r (Nat.le_of_lt hr) π₂ :=
      Path.bounded_of_succ_bounded_of_no_new (V := V) r hr π₂ hB₂_succ hno₂

    have hle₁ : d (V := V) w r x v ≤ wt (V := V) w π₁ := by
      rw [← hi_eqv]
      exact IHr π₁ hB₁

    have hle₂ : d (V := V) w r v y ≤ wt (V := V) w π₂ := by
      rw [← hi_eqv]
      exact IHr π₂ hB₂

    have hsplit : wt (V := V) w π' = wt (V := V) w π₁ + wt (V := V) w π₂ := by
      have hdrop_ne : π'.vs.drop i.1 ≠ [] := by
        intro h
        have hlen0 : (π'.vs.drop i.1).length = 0 := by simp [h]
        have hle : π'.vs.length ≤ i.1 := by
          have hd : (π'.vs.drop i.1).length = π'.vs.length - i.1 := List.length_drop
          rw [hlen0] at hd; omega
        exact Nat.not_lt_of_le hle i.2
      have hmeet : (π'.vs.take (i.1 + 1)).getLast? = (π'.vs.drop i.1).head? := by
        have hlast : (π'.vs.take (i.1 + 1)).getLast? = some (π'.vs.get i) :=
          getLast?_take_succ_get (xs := π'.vs) (k := i.1) (hk := i.2)
        have hhead : (π'.vs.drop i.1).head? = some (π'.vs.get i) := by
          rw [List.head?_drop, List.getElem?_eq_getElem i.2]; rfl
        simpa [hlast, hhead]
      have := pathWeight_join (V := V) (w := w)
        (vs₁ := π'.vs.take (i.1 + 1)) (vs₂ := π'.vs.drop i.1) hdrop_ne hmeet
      simpa [wt, π₁, π₂, Path.prefixAt, Path.suffixAt, joinLists] using this

    have hmin_right : d (V := V) w (r + 1) x y ≤ d (V := V) w r x v + d (V := V) w r v y := by
      rw [hrec]
      exact min_le_right _ _

    have : d (V := V) w (r + 1) x y ≤ wt (V := V) w π₁ + wt (V := V) w π₂ :=
      le_trans hmin_right (add_le_add hle₁ hle₂)

    simpa [hsplit] using this

  · have hij : i.1 < j.1 := by
      have hle : i.1 ≤ j.1 := Finset.min'_le_max' S hS_nonempty
      have hne : i.1 ≠ j.1 := by
        intro h
        apply hij_eq
        exact Fin.ext h
      exact Nat.lt_of_le_of_ne hle hne

    have hi0 : 0 < i.1 ∧ i.1 + 1 < π'.vs.length := ⟨hi_int.1, hi_int.2.1⟩
    have hj0 : 0 < j.1 ∧ j.1 + 1 < π'.vs.length := ⟨hj_int.1, hj_int.2.1⟩

    rcases Path.remove_between_two_occurrences (V := V) (w := w) hnc (π := π') (v := v)
      i j hi0 hj0 hij hi_int.2.2 hj_int.2.2 with ⟨π'', hvs_eq, hwt_le, hcount_lt⟩

    have hB' : Path.Bounded (V := V) (r + 1) (Nat.succ_le_of_lt hr) π'' := by
      intro t htpos htlt
      let A := π'.vs.take (i.1 + 1)
      let B := π'.vs.drop (j.1 + 1)
      have hALen : A.length = i.1 + 1 := by
        simpa [A, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_int.2.1)] using hi_int.2.1
      have hlen_AB : (A ++ B).length = π''.vs.length := (congr_arg List.length hvs_eq.symm)
      by_cases ht_left : t.1 < A.length
      · have hAp : t.1 < (A ++ B).length := by rw [List.length_append]; exact Nat.lt_add_right B.length (by omega)
        have h_link : π''.vs.get t = (A ++ B).get ⟨t.1, hAp⟩ := by
          rw [List.get_of_eq π''.vs (A ++ B) hvs_eq t]; congr 1
        have hget : (A ++ B).get ⟨t.1, hAp⟩ = A.get ⟨t.1, ht_left⟩ :=
          List.get_append_left A B ⟨t.1, ht_left⟩ hAp
        have ht_lt_len : t.1 < π'.vs.length := Nat.lt_trans (Nat.lt_of_lt_of_eq ht_left hALen) hi_int.2.1
        have hAget : A.get ⟨t.1, ht_left⟩ = π'.vs.get ⟨t.1, ht_lt_len⟩ := by
          simp only [A]; exact List.get_take π'.vs (i.1 + 1) ⟨t.1, ht_left⟩
        have hi_internal : t.1 + 1 < π'.vs.length := by
          have h1 := Nat.succ_lt_succ ht_left
          rw [hALen] at h1
          exact Nat.lt_of_lt_of_le h1 (Nat.succ_le_of_lt hi_int.2.1)
        have heq : π''.vs.get t = π'.vs.get ⟨t.1, ht_lt_len⟩ := by rw [h_link, hget, hAget]
        rw [heq]
        exact hB ⟨t.1, ht_lt_len⟩ htpos hi_internal
      · have ht_ge : A.length ≤ t.1 := Nat.le_of_not_lt ht_left
        have hAB_len : t.1 < (A ++ B).length := hlen_AB.symm ▸ t.2
        have h_link : π''.vs.get t = (A ++ B).get ⟨t.1, hAB_len⟩ := by
          rw [List.get_of_eq π''.vs (A ++ B) hvs_eq t]; congr 1
        have hsub : t.1 - A.length < B.length := by
          rw [List.length_append, hALen] at hAB_len
          omega
        have hk_internal : j.1 + 1 + (t.1 - A.length) + 1 < π'.vs.length := by
          rw [show B = π'.vs.drop (j.1 + 1) from rfl, List.length_drop] at hsub
          have hk_lt' : j.1 + 1 + (t.1 - A.length) < π'.vs.length := by
            have h_add := Nat.add_lt_add_right hsub (j.1 + 1)
            rw [Nat.sub_add_cancel (Nat.le_of_lt hj_int.2.1)] at h_add
            rwa [Nat.add_comm (j.1 + 1) (t.1 - A.length)]
          have h_count : (A ++ B).length < π'.vs.length := hlen_AB.symm ▸ (hL.symm ▸ hcount_lt)
          have hBlen : B.length = π'.vs.length - (j.1 + 1) := by
            rw [show B = π'.vs.drop (j.1 + 1) from rfl, List.length_drop]
          have h_count_eq : (A ++ B).length = (i.1 + 1) + (π'.vs.length - (j.1 + 1)) := by
            rw [List.length_append, hALen, hBlen]
          have h_count' : (i.1 + 1) + (π'.vs.length - (j.1 + 1)) < π'.vs.length := h_count_eq ▸ h_count
          have h_ij : i.1 ≤ j.1 := Finset.le_max' S i hi_mem
          omega
        have hk_lt : j.1 + 1 + (t.1 - A.length) < π'.vs.length := Nat.lt_of_succ_lt hk_internal
        have hk_pos : 0 < j.1 + 1 + (t.1 - A.length) := by omega
        have hget_right : (A ++ B).get ⟨t.1, hAB_len⟩ = B.get ⟨t.1 - A.length, hsub⟩ :=
          List.get_append_right A B ⟨t.1, hAB_len⟩ ht_ge hsub
        have hBget : B.get ⟨t.1 - A.length, hsub⟩ = π'.vs.get ⟨j.1 + 1 + (t.1 - A.length), hk_lt⟩ :=
          (List.get_drop π'.vs (j.1 + 1) ⟨t.1 - A.length, hsub⟩).trans
            (List.get_congr_fin π'.vs ⟨(t.1 - A.length) + (j.1 + 1), lt_length_of_lt_length_drop (xs := π'.vs) (n := j.1 + 1) (k := t.1 - A.length) hsub⟩ ⟨j.1 + 1 + (t.1 - A.length), hk_lt⟩ (Nat.add_comm (t.1 - A.length) (j.1 + 1)))
        have heq : π''.vs.get t = π'.vs.get ⟨j.1 + 1 + (t.1 - A.length), hk_lt⟩ := by
          rw [h_link, hget_right, hBget]
        rw [heq]
        exact hB ⟨j.1 + 1 + (t.1 - A.length), hk_lt⟩ hk_pos hk_internal

    have hlen' : π''.vs.length < L' := by
      simpa [hL] using hcount_lt

    have : d (V := V) w (r + 1) x y ≤ wt (V := V) w π'' :=
      IH π''.vs.length hlen' π'' rfl hB'

    exact le_trans this hwt_le

/-- For `r ≤ nV`, the minimum weight of an r-bounded path from `x` to `y` is at least `d w r x y`.
    Proof by induction on `r`; the step uses path shortening when the new vertex appears ≥ twice. -/
theorem d_min_of_bounded (w : V → V → EReal) (hnc : NoNegCycles (V := V) w) (r : ℕ)
    (hr : r ≤ nV (V := V)) (x y : V) (π : Path (V := V) x y) (hπ : Path.Bounded (V := V) r hr π) :
    d (V := V) w r x y ≤ wt (V := V) w π := by
  revert hr x y π hπ
  induction r with
  | zero =>
    intro hr x y π hπ
    by_cases heq : x = y
    · subst heq
      simp only [d_zero, wt]
      by_cases hlen : π.vs.length ≤ 2
      · have hpos : 1 ≤ π.vs.length := Nat.succ_le_iff.mpr (List.length_pos_of_ne_nil (Path.nonempty_explicit π))
        have hlen_eq : π.vs.length = 1 ∨ π.vs.length = 2 := by omega
        rcases hlen_eq with h1 | h2
        · -- length = 1: π.vs = [x], wt = 0
          have hvs : π.vs = [x] := by
            cases hvs' : π.vs with
            | nil => exact False.elim (absurd (List.eq_nil_of_length_eq_zero (by rw [hvs']; exact List.length_nil)) (Path.nonempty_explicit π))
            | cons a t =>
              rw [hvs'] at h1
              have ht_len : t.length = 0 := by simp only [List.length_cons] at h1; omega
              have ht : t = [] := by cases t with | nil => rfl | cons c t'' => exfalso; simp only [List.length_cons] at ht_len; omega
              have hvs'' : π.vs = [a] := hvs'.trans ((congr_arg (fun s => a :: s) ht).trans (by simp))
              have H : [a].head? = some x := (congr_arg List.head? hvs'').symm.trans π.head_eq
              exact (hvs'.symm.trans hvs'').trans (List.singleton_inj.mpr (Option.some_inj.mp ((by rfl : [a].head? = some a).symm.trans H)))
          simp [hvs]
        · -- length = 2: π.vs = [x,x], wt = w x x ≥ 0 by NoNegCycles
          have hvs_eq : π.vs = [x, x] := by
            cases hvs' : π.vs with
            | nil => exact False.elim (absurd (List.eq_nil_of_length_eq_zero (by rw [hvs']; exact List.length_nil)) (Path.nonempty_explicit π))
            | cons a t =>
              rw [hvs'] at h2
              have ht_len : t.length = 1 := by simp only [List.length_cons] at h2; omega
              cases t with
              | nil => exfalso; rw [List.length_nil] at ht_len; omega
              | cons b t' =>
                have ht' : t' = [] := by cases t' with | nil => rfl | cons _ _ => exfalso; simp only [List.length_cons] at ht_len; omega
                rw [ht'] at hvs'
                have Hhead : (a :: b :: []).head? = some x := (congr_arg List.head? hvs').symm.trans π.head_eq
                have Hlast : (a :: b :: []).getLast? = some x := (congr_arg List.getLast? hvs').symm.trans π.last_eq
                simp only [List.head?, List.getLast?] at Hhead Hlast
                congr 2
                · exact Option.some_inj.mp Hhead
                · exact Option.some_inj.mp Hlast
          rw [hvs_eq, pathWeight_pair]
          have H := hnc [x, x] ⟨Nat.le_refl 2, rfl⟩
          rw [pathWeight_pair] at H
          exact H
      · push_neg at hlen
        exfalso
        have h1 : 1 < π.vs.length := Nat.lt_trans (Nat.succ_lt_succ Nat.zero_lt_one) hlen
        have h2 : 2 < π.vs.length := hlen
        have hπ' := hπ ⟨1, h1⟩ (Nat.zero_lt_one) h2
        rw [firstVertices_zero (V := V)] at hπ'
        exact Finset.notMem_empty _ hπ'
    · by_cases hlen : π.vs.length ≤ 2
      · -- π.vs = [x,y], so wt π = w x y = d 0 x y
        have hpos : 1 ≤ π.vs.length := Nat.succ_le_iff.mpr (List.length_pos_of_ne_nil (Path.nonempty_explicit π))
        have hnot1 : π.vs.length ≠ 1 := by
          intro h1len
          have hvs : π.vs = [x] := by
            cases hvs' : π.vs with
            | nil => exact False.elim (absurd (List.eq_nil_of_length_eq_zero (by rw [hvs']; exact List.length_nil)) (Path.nonempty_explicit π))
            | cons a t =>
              rw [hvs'] at h1len
              have ht_len : t.length = 0 := by simp only [List.length_cons] at h1len; omega
              have ht : t = [] := by cases t with | nil => rfl | cons c t'' => exfalso; simp only [List.length_cons] at ht_len; omega
              have hvs'' : π.vs = [a] := hvs'.trans ((congr_arg (fun s => a :: s) ht).trans (by simp))
              have H : [a].head? = some x := (congr_arg List.head? hvs'').symm.trans π.head_eq
              exact (hvs'.symm.trans hvs'').trans (List.singleton_inj.mpr (Option.some_inj.mp ((by rfl : [a].head? = some a).symm.trans H)))
          have hlast := π.last_eq; rw [hvs, List.getLast?] at hlast
          exact heq (Option.some_inj.mp hlast)
        have hlen_eq : π.vs.length = 2 := by omega
        have hvs_eq : π.vs = [x, y] := by
          cases hvs' : π.vs with
          | nil => exact False.elim (absurd (List.eq_nil_of_length_eq_zero (by rw [hvs']; exact List.length_nil)) (Path.nonempty_explicit π))
          | cons a t =>
            rw [hvs'] at hlen_eq
            have ht_len : t.length = 1 := by simp only [List.length_cons] at hlen_eq; omega
            cases t with
            | nil => exfalso; rw [List.length_nil] at ht_len; omega
            | cons b t' =>
              have ht' : t' = [] := by cases t' with | nil => rfl | cons _ _ => exfalso; simp only [List.length_cons] at ht_len; omega
              rw [ht'] at hvs'
              have Hhead : (a :: b :: []).head? = some x := (congr_arg List.head? hvs').symm.trans π.head_eq
              have Hlast : (a :: b :: []).getLast? = some y := (congr_arg List.getLast? hvs').symm.trans π.last_eq
              simp only [List.head?, List.getLast?] at Hhead Hlast
              congr 2
              · exact Option.some_inj.mp Hhead
              · exact Option.some_inj.mp Hlast
        simp only [d_zero, wt, hvs_eq, pathWeight_pair, heq]
        exact le_refl (w x y)
      · push_neg at hlen
        exfalso
        have h1 : 1 < π.vs.length := Nat.lt_trans (Nat.succ_lt_succ Nat.zero_lt_one) hlen
        have h2 : 2 < π.vs.length := hlen
        have hπ' := hπ ⟨1, h1⟩ (Nat.zero_lt_one) h2
        rw [firstVertices_zero (V := V)] at hπ'
        exact Finset.notMem_empty _ hπ'
  | succ r ih =>
    intro hr x y π hπ
    have hlt : r < nV (V := V) := Nat.lt_of_succ_le hr
    -- specialize the induction hypothesis at level `r` and bound `Nat.le_of_lt hlt`
    have IHr :
        ∀ {x y : V} (π : Path (V := V) x y),
          Path.Bounded (V := V) r (Nat.le_of_lt hlt) π →
          d (V := V) w r x y ≤ wt (V := V) w π :=
      fun {x y} π hπ =>
        ih (Nat.le_of_lt hlt) x y π hπ
    exact d_min_of_bounded_succ (w := w) hnc r hlt IHr x y π hπ

/-- **Theorem 8.2 (Floyd–Warshall):** `d w nV x y` is a lower bound on the weight of any path
    from `x` to `y`. (Every path is nV-bounded.) -/
theorem d_le_pathWeight (w : V → V → EReal) (hnc : NoNegCycles (V := V) w) (x y : V)
    (π : Path (V := V) x y) :
    d (V := V) w (nV (V := V)) x y ≤ wt (V := V) w π := by
  classical
  have : Path.Bounded (V := V) (nV (V := V)) (Nat.le_refl _) π := by
    intro i _ _
    rw [firstVertices_nV (V := V)]
    exact Finset.mem_univ _
  exact d_min_of_bounded (w := w) hnc (nV (V := V)) (Nat.le_refl (nV (V := V))) x y π this

/-- For every `r ≤ nV` and every `x, y`, there exists an r-bounded path from `x` to `y` with weight `d w r x y`. -/
lemma d_attained_aux (w : V → V → EReal) (r : ℕ) (hr : r ≤ nV (V := V)) (x y : V) :
    ∃ π : Path (V := V) x y,
      Path.Bounded (V := V) r hr π ∧ wt (V := V) w π = d (V := V) w r x y := by
  revert x y
  induction r with
  | zero =>
    intro x y
    have hr0 : 0 ≤ nV (V := V) := Nat.zero_le _
    by_cases hxy : x = y
    · subst hxy
      refine ⟨⟨[x], by simp, by simp⟩, ?_, by simp [wt, d_zero]⟩
      intro i hi_pos hi_lt
      simp only [firstVertices_zero, Finset.notMem_empty, List.length] at *
      have hi := Fin.le_last i
      omega
    · refine ⟨⟨[x, y], by simp, by simp⟩, ?_, by simp [wt, d_zero, hxy]⟩
      intro i hi_pos hi_lt
      simp only [firstVertices_zero, Finset.notMem_empty, List.length] at *
      have hi := Fin.le_last i
      omega
  | succ r ih =>
    intro x y
    have hr_lt : r < nV (V := V) := Nat.lt_of_succ_le hr
    have hr_le : r ≤ nV (V := V) := Nat.le_of_lt hr_lt
    let v := vertexAt (V := V) ⟨r, hr_lt⟩
    have hrec : d (V := V) w (r + 1) x y
        = min (d (V := V) w r x y) (d (V := V) w r x v + d (V := V) w r v y) := by
      simpa [v] using d_succ_lt (V := V) (w := w) (l := r) hr_lt x y
    obtain ⟨πxy, hBxy, hwxy⟩ := ih hr_le x y
    obtain ⟨πxv, hBxv, hwxv⟩ := ih hr_le x v
    obtain ⟨πvy, hBvy, hwvy⟩ := ih hr_le v y
    obtain hle | hle := le_total (d (V := V) w r x y) (d (V := V) w r x v + d (V := V) w r v y)
    · refine ⟨πxy, ?_, ?_⟩
      · intro i hi_pos hi_lt
        exact firstVertices_monotone r (r + 1) hr_le (Nat.succ_le_of_lt hr_lt) (Nat.le_succ r)
          (hBxy i hi_pos hi_lt)
      · rw [hrec, min_eq_left hle, hwxy]
    · refine ⟨Path.join πxv πvy, Path.join_bounded r hr_lt x v y πxv πvy hBxv hBvy
        (vertexAt_mem_firstVertices_succ r hr_lt), ?_⟩
      rw [hrec, min_eq_right hle, Path.join_weight, hwxv, hwvy]

/-- There exists a path from `x` to `y` whose weight is at most `d w nV x y`. -/
theorem d_attained (w : V → V → EReal) (_hnc : NoNegCycles (V := V) w) (x y : V)
    (_hxy : Nonempty (Path (V := V) x y)) :
    ∃ π : Path (V := V) x y, wt (V := V) w π ≤ d (V := V) w (nV (V := V)) x y := by
  obtain ⟨π, hB, hwt⟩ := d_attained_aux (V := V) w (nV (V := V)) (Nat.le_refl _) x y
  exact ⟨π, hwt.le⟩

/-- **Theorem 8.2:** If there exists a path from `x` to `y` and no negative cycles,
    then `d w nV x y` equals the minimum path weight (the weight of some shortest path). -/
theorem theorem8_2 (w : V → V → EReal) (hnc : NoNegCycles (V := V) w) (x y : V)
    (hxy : Nonempty (Path (V := V) x y)) :
    ∃ π0 : Path (V := V) x y,
      wt (V := V) w π0 = d (V := V) w (nV (V := V)) x y ∧
      ∀ π : Path (V := V) x y, d (V := V) w (nV (V := V)) x y ≤ wt (V := V) w π := by
  obtain ⟨π0, hlen0, hmin⟩ := theorem8_1 (V := V) (w := w) hnc x y hxy
  refine ⟨π0, le_antisymm ?_ (d_le_pathWeight (V := V) (w := w) hnc x y π0), fun π =>
    d_le_pathWeight (V := V) (w := w) hnc x y π⟩
  obtain ⟨π, hπ⟩ := d_attained (V := V) (w := w) hnc x y hxy
  exact le_trans (hmin π) hπ

end FloydWarshall
