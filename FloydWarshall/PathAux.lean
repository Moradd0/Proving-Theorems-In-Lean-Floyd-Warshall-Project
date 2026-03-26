import FloydWarshall.Lemmas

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


namespace Path

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Removing the cycle between two internal occurrences of `v` yields a path with weight ≤ and strictly shorter list.
    The returned path's vertex list is `π.vs.take (i.1+1) ++ π.vs.drop (j.1+1)`. -/
lemma remove_between_two_occurrences (w : V → V → EReal) (hnc : NoNegCycles (V := V) w) {x y : V}
    (π : Path (V := V) x y) (v : V) (i j : Fin π.vs.length)
    (hi0 : 0 < i.1 ∧ i.1 + 1 < π.vs.length) (hj0 : 0 < j.1 ∧ j.1 + 1 < π.vs.length)
    (hij : i.1 < j.1) (hi_eqv : π.vs.get i = v) (hj_eqv : π.vs.get j = v) :
    ∃ π' : Path (V := V) x y,
      π'.vs = π.vs.take (i.1 + 1) ++ π.vs.drop (j.1 + 1) ∧
      wt (V := V) w π' ≤ wt (V := V) w π ∧ π'.vs.length < π.vs.length := by
  let preL : List V := π.vs.take (i.1 + 1)
  let cycle : List V := (π.vs.drop i.1).take (j.1 - i.1 + 1)
  let suffix : List V := π.vs.drop j.1
  let updated : List V := preL ++ suffix.tail

  have updated_head : updated.head? = some x := by
    cases hvs : π.vs with
    | nil => cases (Path.nonempty_explicit (π := π)) hvs
    | cons a t =>
      have ha : a = x := by simpa [hvs] using π.head_eq
      subst ha
      simp [updated, preL, suffix, hvs]

  have hsuffix_ne : suffix ≠ [] := by
    intro h
    have : suffix.length = 0 := by simp [h]
    have : π.vs.length - j.1 = 0 := by simpa [suffix, List.length_drop] using this
    exact Nat.not_lt_of_le (Nat.sub_eq_zero_iff_le.mp this) j.2

  have updated_last : updated.getLast? = some y := by
    have hsuffix_last : suffix.getLast? = some y := by
      have : suffix.getLast? = π.vs.getLast? := by
        simpa [suffix] using (getLast?_drop_of_ne_nil (xs := π.vs) (n := j.1) (by simpa [suffix] using hsuffix_ne))
      simpa [this] using π.last_eq
    cases hs : suffix with
    | nil => cases hsuffix_ne (by simpa [suffix] using hs)
    | cons s t =>
      cases ht : t with
      | nil =>
        have hy : s = y := by simpa [hs, ht] using hsuffix_last
        have hv : v = s := by
          have : suffix.head? = some (π.vs.get j) := by
            simpa [suffix] using (List.head?_drop (l := π.vs) (i := j.1) j.2)
          have hs_eq : s = π.vs.get j := Option.some_inj.mp (by simpa [hs, ht] using this)
          exact Eq.symm (hs_eq.trans hj_eqv)
        have hpre_last : preL.getLast? = some y := by
          have : preL.getLast? = some v := by
            rw [← hi_eqv]
            simpa [preL] using getLast?_take_succ_get (xs := π.vs) (k := i.1) (hk := i.2)
          simpa [hv, hy] using this
        simpa [updated, hs, ht] using hpre_last
      | cons b t' =>
        have htail_ne : suffix.tail ≠ [] := by simpa [hs, ht]
        have : updated.getLast? = suffix.tail.getLast? :=
          getLast?_append_right (l₁ := preL) (l₂ := suffix.tail) htail_ne
        have hs_len : suffix.length ≥ 2 := by simp [hs, ht]
        have htail_last : suffix.tail.getLast? = suffix.getLast? :=
          getLast?_tail_eq_getLast? (xs := suffix) hs_len
        calc updated.getLast?
            = suffix.tail.getLast? := by simpa [updated] using this
          _ = suffix.getLast? := by simpa using htail_last
          _ = some y := by simpa using hsuffix_last

  let π' : Path (V := V) x y := ⟨updated, updated_head, updated_last⟩

  have hlen_updated_lt : updated.length < π.vs.length := by
    have hpre_len : preL.length = i.1 + 1 := by
      have hle : i.1 + 1 ≤ π.vs.length := Nat.le_of_lt hi0.2
      simpa [preL, List.length_take, Nat.min_eq_left hle]
    have hsuf_tail_len : suffix.tail.length = π.vs.length - (j.1 + 1) := by
      calc suffix.tail.length = suffix.length - 1 := by simp
        _ = (π.vs.length - j.1) - 1 := by simp [suffix]
        _ = π.vs.length - (j.1 + 1) := by omega
    calc updated.length = preL.length + suffix.tail.length := by simp [updated]
      _ = (i.1 + 1) + (π.vs.length - (j.1 + 1)) := by simp [hpre_len, hsuf_tail_len]
      _ < π.vs.length := by omega

  have hpre_last : preL.getLast? = some v := by
    rw [← hi_eqv]
    simpa [preL] using getLast?_take_succ_get (xs := π.vs) (k := i.1) (hk := i.2)

  have hcycle_len : cycle.length ≥ 2 := by
    let k : Nat := j.1 - i.1 + 1
    have hk2 : k ≥ 2 := by omega
    have hk_le : k ≤ (π.vs.drop i.1).length := by
      have hi1le : i.1 ≤ j.1 := Nat.le_of_lt hij
      have hj1le : j.1 + 1 ≤ π.vs.length := Nat.le_of_lt hj0.2
      simp [List.length_drop]; omega
    have hlen_eq : cycle.length = k := by
      simp only [cycle, List.length_take]; rw [Nat.min_eq_left hk_le]
    simpa [hlen_eq] using hk2

  have hcycle_head : cycle.head? = some v := by
    have hdrop_ne : (π.vs.drop i.1) ≠ [] := by
      intro h
      have : (π.vs.drop i.1).length = 0 := by simp [h]
      have : π.vs.length - i.1 = 0 := by simpa [List.length_drop] using this
      exact Nat.not_lt_of_le (Nat.sub_eq_zero_iff_le.mp this) i.2
    cases hdrop : π.vs.drop i.1 with
    | nil => cases hdrop_ne (by simpa [hdrop])
    | cons a t =>
      have ha : a = v := by
        have : (π.vs.drop i.1).head? = some v := by
          rw [List.head?_drop, List.getElem?_eq_getElem i.2]
          exact congr_arg Option.some hi_eqv
        simpa [hdrop] using this
      subst ha; simp [cycle, hdrop]

  have hcycle_last : cycle.getLast? = some v := by
    have hk : (j.1 - i.1) < (π.vs.drop i.1).length := by
      have hi1le : i.1 ≤ j.1 := Nat.le_of_lt hij
      simp [List.length_drop]; omega
    have hlast_seg :
        ((π.vs.drop i.1).take (j.1 - i.1 + 1)).getLast? = some ((π.vs.drop i.1).get ⟨j.1 - i.1, hk⟩) := by
      simpa using (getLast?_take_succ_get (xs := π.vs.drop i.1) (k := j.1 - i.1) (hk := hk))
    have hget : (π.vs.drop i.1).get ⟨j.1 - i.1, hk⟩ = π.vs.get j := by
      have hi1le : i.1 ≤ j.1 := Nat.le_of_lt hij
      have hshift := get_drop_add (xs := π.vs) (n := i.1) (k := j.1 - i.1) hk
      have hadd : (j.1 - i.1) + i.1 = j.1 := Nat.sub_add_cancel hi1le
      simpa [hadd] using hshift
    calc cycle.getLast?
        = ((π.vs.drop i.1).take (j.1 - i.1 + 1)).getLast? := rfl
      _ = some ((π.vs.drop i.1).get ⟨j.1 - i.1, hk⟩) := hlast_seg
      _ = some (π.vs.get j) := by rw [hget]
      _ = some v := by rw [hj_eqv]

  have hcyc : IsCycleAt v cycle := ⟨hcycle_len, hcycle_head, hcycle_last⟩

  have hsuf_head : suffix.head? = some v := by
    have : suffix.head? = some (π.vs.get j) := by
      simpa [suffix] using (List.head?_drop (l := π.vs) (i := j.1) j.2)
    rw [this, hj_eqv]

  have hdecomp :
      pathWeight (V := V) w (preL ++ cycle.tail ++ suffix.tail)
        = pathWeight (V := V) w (preL ++ suffix.tail) + pathWeight (V := V) w cycle :=
    pathWeight_removeCycle_decomp (V := V) (w := w) (pre := preL) (cycle := cycle) (suffix := suffix)
      (v := v) hpre_last hcyc hsuffix_ne hsuf_head

  have hfull : preL ++ cycle.tail ++ suffix.tail = π.vs := by
    let d : List V := π.vs.drop i.1
    have hd : d = cycle ++ d.drop (j.1 - i.1 + 1) := by
      simpa [d, cycle, List.take_append_drop]
    have hrem : d.drop (j.1 - i.1 + 1) = suffix.tail := by
      have : d.drop (j.1 - i.1 + 1) = π.vs.drop (i.1 + (j.1 - i.1 + 1)) := by simpa [d, List.drop_drop]
      have hadd : i.1 + (j.1 - i.1 + 1) = j.1 + 1 := by omega
      have hsuf_tail : suffix.tail = π.vs.drop (j.1 + 1) := by
        exact (drop_succ_eq_tail_drop (xs := π.vs) (n := j.1)).symm
      simpa [this, hadd, hsuf_tail]
    have hd' : d = cycle ++ suffix.tail := by simpa [hrem] using hd
    have hsplit : π.vs = preL ++ d.tail := by
      have htake_drop : π.vs = π.vs.take (i.1 + 1) ++ π.vs.drop (i.1 + 1) := (List.take_append_drop (i.1 + 1) π.vs).symm
      have hdrop_tail : π.vs.drop (i.1 + 1) = d.tail := by exact drop_succ_eq_tail_drop (xs := π.vs) (n := i.1)
      simpa [preL, hdrop_tail, List.append_assoc] using htake_drop
    have hcycle_ne : cycle ≠ [] := by
      intro hc
      have : cycle.length = 0 := by simp [hc]
      omega
    have htail : d.tail = cycle.tail ++ suffix.tail := by
      rw [hd']; exact tail_append_of_ne_nil (l₁ := cycle) (l₂ := suffix.tail) hcycle_ne
    calc preL ++ cycle.tail ++ suffix.tail
        = preL ++ (cycle.tail ++ suffix.tail) := by simp [List.append_assoc]
      _ = preL ++ d.tail := by rw [htail]
      _ = π.vs := by simpa [hsplit]

  have hcycle_nonneg : (0 : EReal) ≤ pathWeight (V := V) w cycle := by
    have hIsCycle : IsCycle (V := V) cycle := by
      refine ⟨hcycle_len, ?_⟩; simpa [hcycle_head, hcycle_last]
    exact hnc cycle hIsCycle

  have hwt_le : wt (V := V) w π' ≤ wt (V := V) w π := by
    have hwtπ : wt (V := V) w π = pathWeight (V := V) w (preL ++ cycle.tail ++ suffix.tail) := by simp [wt, hfull]
    have hwtπ' : wt (V := V) w π' = pathWeight (V := V) w (preL ++ suffix.tail) := by simp [wt, π', updated]
    calc wt (V := V) w π'
        = pathWeight (V := V) w (preL ++ suffix.tail) := by simpa [hwtπ']
      _ ≤ pathWeight (V := V) w (preL ++ suffix.tail) + pathWeight (V := V) w cycle := by simpa using (le_add_of_nonneg_right hcycle_nonneg)
      _ = pathWeight (V := V) w (preL ++ cycle.tail ++ suffix.tail) := by simpa [hdecomp] using (Eq.symm hdecomp)
      _ = wt (V := V) w π := by simpa [hwtπ]

  have hvs_eq : π'.vs = π.vs.take (i.1 + 1) ++ π.vs.drop (j.1 + 1) := by
    dsimp only [π', updated, preL, suffix]
    rw [(drop_succ_eq_tail_drop (xs := π.vs) (n := j.1)).symm]
  exact ⟨π', And.intro hvs_eq (And.intro hwt_le hlen_updated_lt)⟩

end Path

/-- A simple pigeonhole principle for lists over a finite type. -/
theorem pigeonhole_indices
  (vs : List V)
  (hlen : nV (V := V) < vs.length)
  : ∃ i j : Fin vs.length, i ≠ j ∧ vs.get i = vs.get j := by
  classical
  let f : Fin vs.length → V := fun i => vs.get i

  have : ¬ Function.Injective f := by
    intro hinj
    have hcard : Fintype.card (Fin vs.length) ≤ Fintype.card V :=
      Fintype.card_le_of_injective f hinj
    have : vs.length ≤ nV (V := V) := by
      simpa [nV, Fintype.card_fin] using hcard
    exact (not_lt_of_ge this) hlen

  rcases (Function.not_injective_iff.mp this) with ⟨i, j, hij_eq, hij_ne⟩
  refine ⟨i, j, hij_ne, ?_⟩
  simpa [f] using hij_eq


end FloydWarshall
