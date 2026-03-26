import FloydWarshall.PathAux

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

/-! Lemma 8.1 (Path shortening)

Let `w : V × V → ℝ∞` be a weighted directed graph without negative cycles.
If `π` is a path from `x` to `y` with length `l ≥ |V|`, then there exists a path `π'` from `x` to `y`
with length `l' < l` such that `wt(π') ≤ wt(π)`.

**Proof idea:** By the pigeonhole principle, the path has at least two indices `i < j` with the same
vertex. Removing the cycle segment between them yields a shorter path; the removed segment is a cycle
and has nonnegative weight (no negative cycles), so the new path has weight ≤ the original.
-/

/-- **Lemma 8.1:** If `π` has length ≥ |V|, there exists a path `π'` from `x` to `y` with
    `π'.length < π.length` and `wt(π') ≤ wt(π)`. -/
theorem shorten
  (w : V → V → EReal)
  (hnc : NoNegCycles (V := V) w)
  {x y : V} (π : Path (V := V) x y)
  (hlen : π.length ≥ nV (V := V))
  : ∃ π' : Path (V := V) x y,
      π'.length < π.length ∧ wt (V := V) w π' ≤ wt (V := V) w π := by
  classical
  have hlong : nV (V := V) < π.vs.length := long_path_list_length (V := V) (π := π) hlen
  rcases pigeonhole_indices (V := V) (vs := π.vs) hlong with ⟨i, j, hij_ne, hij_eq⟩

  -- Order indices so we have i0 < j0 with the same vertex at both.
  have hne_val : i.val ≠ j.val := by
    intro h
    apply hij_ne
    exact Fin.ext h

  let i0 : Fin π.vs.length :=
    if h : i.val < j.val then i else j
  let j0 : Fin π.vs.length :=
    if h : i.val < j.val then j else i

  have hi0j0 : i0.val < j0.val := by
    by_cases h : i.val < j.val
    · simpa [i0, j0, h] using h
    · have hj : j.val < i.val := by
        rcases Nat.lt_or_gt_of_ne hne_val with hij | hji
        · exact (False.elim (h hij))
        · exact hji
      simpa [i0, j0, h] using hj

  have hvi : π.vs.get i0 = π.vs.get j0 := by
    by_cases h : i.val < j.val
    · simpa [i0, j0, h] using hij_eq
    · simpa [i0, j0, h] using hij_eq.symm

  -- Split path into prefix, cycle segment, and suffix at the repeated vertex.
  let preL : List V := π.vs.take (i0.val + 1)
  let cycle : List V := (π.vs.drop i0.val).take (j0.val - i0.val + 1)
  let suffix : List V := π.vs.drop j0.val
  let v : V := π.vs.get i0
  let updated : List V := preL ++ suffix.tail

  have updated_head : updated.head? = some x := by
    cases hvs : π.vs with
    | nil =>
        cases (Path.nonempty_explicit (π := π)) hvs
    | cons a t =>
        -- from π.head_eq we get a = x
        have ha : a = x := by
          simpa [hvs] using π.head_eq
        subst ha
        -- now `preL` begins with `x`, so `updated` begins with `x`
        simp [updated, preL, suffix, hvs]

  have hsuffix_ne : suffix ≠ [] := by
    -- since j0 < π.vs.length, dropping j0 cannot give []
    intro h
    have : suffix.length = 0 := by simp [h]
    have : π.vs.length - j0.val = 0 := by simpa [suffix, List.length_drop] using this
    have : π.vs.length ≤ j0.val := by omega
    exact Nat.not_lt_of_le this j0.isLt

  have updated_last : updated.getLast? = some y := by
    have hsuffix_last : suffix.getLast? = some y := by
      have : suffix.getLast? = π.vs.getLast? := by
        simpa [suffix] using (getLast?_drop_of_ne_nil (xs := π.vs) (n := j0.val) (by simpa [suffix] using hsuffix_ne))
      simpa [this] using π.last_eq

    cases hs : suffix with
    | nil =>
        cases hsuffix_ne (by simpa [suffix] using hs)
    | cons s t =>
        cases ht : t with
        | nil =>
            have hy : s = y := by simpa [hs, ht] using hsuffix_last
            have hv : v = s := by
              have : suffix.head? = some (π.vs.get j0) := by
                simpa [suffix] using (List.head?_drop (l := π.vs) (i := j0.val) j0.isLt)
              have : some s = some (π.vs.get j0) := by simpa [hs, ht] using this
              have hs0 : s = π.vs.get j0 := by simpa using this
              simpa [v, hs0] using congrArg id hvi
            have hpre_last : preL.getLast? = some y := by
              have : preL.getLast? = some v := by
                simpa [preL] using (getLast?_take_succ_get (xs := π.vs) (k := i0.val) (hk := i0.isLt))
              simpa [hv, hy] using this
            simpa [updated, hs, ht] using hpre_last
        | cons b t' =>
            have htail_ne : suffix.tail ≠ [] := by
              simpa [hs, ht]
            have : updated.getLast? = suffix.tail.getLast? :=
              getLast?_append_right (l₁ := preL) (l₂ := suffix.tail) htail_ne
            have hs_len : suffix.length ≥ 2 := by simp [hs, ht]
            have htail_last : suffix.tail.getLast? = suffix.getLast? :=
              getLast?_tail_eq_getLast? (xs := suffix) hs_len
            calc
              updated.getLast? = suffix.tail.getLast? := by
                simpa [updated] using this
              _ = suffix.getLast? := by
                simpa using htail_last
              _ = some y := by
                simpa using hsuffix_last

  let π' : Path (V := V) x y := ⟨updated, updated_head, updated_last⟩

  have hlen_updated_lt : updated.length < π.vs.length := by
    have hpre_len : preL.length = i0.val + 1 := by
      have hle : i0.val + 1 ≤ π.vs.length := Nat.succ_le_of_lt i0.isLt
      simpa [preL, List.length_take, Nat.min_eq_left hle]

    have hsuf_tail_len : suffix.tail.length = π.vs.length - (j0.val + 1) := by
      calc
        suffix.tail.length = suffix.length - 1 := by
          simp
        _ = (π.vs.length - j0.val) - 1 := by
          simp [suffix]
        _ = π.vs.length - (j0.val + 1) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (Nat.sub_sub π.vs.length j0.val 1)

    calc
      updated.length = preL.length + suffix.tail.length := by
        simp [updated]
      _ = (i0.val + 1) + (π.vs.length - (j0.val + 1)) := by
        simp [hpre_len, hsuf_tail_len]
      _ < π.vs.length := by
        have hle : i0.val + 1 ≤ j0.val := Nat.succ_le_of_lt hi0j0
        omega

  have hlen_lt : π'.length < π.length := by
    unfold Path.length
    have hupdated_ne : updated ≠ [] := by
      intro h
      simpa [h] using updated_head
    have hpos : 1 ≤ updated.length := Nat.succ_le_iff.mpr (List.length_pos_of_ne_nil hupdated_ne)
    have h' : updated.length - 1 < π.vs.length - 1 := by
      exact Nat.sub_lt_sub_right hpos hlen_updated_lt
    simpa [π'] using h'


  refine ⟨π', hlen_lt, ?_⟩

  have hpre_last : preL.getLast? = some v := by
    simpa [preL, v] using
      (getLast?_take_succ_get (xs := π.vs) (k := i0.val) (hk := i0.isLt))

  have hcycle_len : cycle.length ≥ 2 := by
    let k : Nat := j0.val - i0.val + 1
    have hk2 : k ≥ 2 := by
      have : i0.val + 1 ≤ j0.val := Nat.succ_le_of_lt hi0j0
      omega

    have hk_le : k ≤ (π.vs.drop i0.val).length := by
      have hi0le : i0.val ≤ j0.val := Nat.le_of_lt hi0j0
      have hj0le : j0.val + 1 ≤ π.vs.length := Nat.succ_le_of_lt j0.isLt
      have hsub : (j0.val + 1) - i0.val ≤ π.vs.length - i0.val :=
        Nat.sub_le_sub_right hj0le i0.val
      have hadd : (j0.val + 1) - i0.val = (j0.val - i0.val) + 1 := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using (Nat.succ_sub hi0le)
      have hgoal : (j0.val - i0.val) + 1 ≤ π.vs.length - i0.val := by
        rw [← hadd]; exact hsub
      have : (π.vs.drop i0.val).length = π.vs.length - i0.val := by rw [List.length_drop]
      rw [this]
      change (j0.val - i0.val + 1) ≤ π.vs.length - i0.val
      exact hgoal

    have hlen_eq : cycle.length = k := by
      have : k ≤ (π.vs.drop i0.val).length := hk_le
      simp only [cycle, List.length_take]
      rw [Nat.min_eq_left this]
    simpa [hlen_eq] using hk2

  have hcycle_head : cycle.head? = some v := by
    have hdrop_ne : (π.vs.drop i0.val) ≠ [] := by
      intro h
      have : (π.vs.drop i0.val).length = 0 := by simp [h]
      have : π.vs.length - i0.val = 0 := by simpa [List.length_drop] using this
      have : π.vs.length ≤ i0.val := by omega
      exact Nat.not_lt_of_le this i0.isLt
    cases hdrop : π.vs.drop i0.val with
    | nil =>
        cases hdrop_ne (by simpa [hdrop])
    | cons a t =>
        have ha : a = v := by
          have : (π.vs.drop i0.val).head? = some v := by
            simpa [v] using (List.head?_drop (l := π.vs) (i := i0.val) i0.isLt)
          simpa [hdrop] using this
        subst ha
        simp [cycle, hdrop]

  have hcycle_last : cycle.getLast? = some v := by
    have hk : (j0.val - i0.val) < (π.vs.drop i0.val).length := by
      have hi0le : i0.val ≤ j0.val := Nat.le_of_lt hi0j0
      simp [List.length_drop]
      omega

    have hlast_seg :
        ((π.vs.drop i0.val).take (j0.val - i0.val + 1)).getLast?
          = some ((π.vs.drop i0.val).get ⟨j0.val - i0.val, hk⟩) := by
      simpa using
        (getLast?_take_succ_get (xs := (π.vs.drop i0.val)) (k := (j0.val - i0.val)) (hk := hk))

    have hget : (π.vs.drop i0.val).get ⟨j0.val - i0.val, hk⟩ = π.vs.get j0 := by
      have hi0le : i0.val ≤ j0.val := Nat.le_of_lt hi0j0
      have hshift := get_drop_add (xs := π.vs) (n := i0.val) (k := (j0.val - i0.val)) hk
      have hadd : (j0.val - i0.val) + i0.val = j0.val := Nat.sub_add_cancel hi0le
      simpa [hadd] using hshift

    have hvj : π.vs.get j0 = v := by
      simpa [v] using hvi.symm

    -- Rewrite hlast_seg using hget and hvj
    calc cycle.getLast?
        = ((π.vs.drop i0.val).take (j0.val - i0.val + 1)).getLast? := by rfl
      _ = some ((π.vs.drop i0.val).get ⟨j0.val - i0.val, hk⟩) := hlast_seg
      _ = some (π.vs.get j0) := by rw [hget]
      _ = some v := by rw [hvj]

  have hcyc : IsCycleAt v cycle := by
    exact ⟨hcycle_len, hcycle_head, hcycle_last⟩

  -- suffix starts at v
  have hsuf_head : suffix.head? = some v := by
    -- head of drop at j0 is the j0-th element
    have : suffix.head? = some (π.vs.get j0) := by
      simpa [suffix] using (List.head?_drop (l := π.vs) (i := j0.val) j0.isLt)
    -- and π.vs.get j0 = v by hvi
    have hvj : π.vs.get j0 = v := by
      simpa [v] using hvi.symm
    rw [this]
    rw [hvj]

  have hdecomp :
      pathWeight (V := V) w (preL ++ cycle.tail ++ suffix.tail)
        = pathWeight (V := V) w (preL ++ suffix.tail) + pathWeight (V := V) w cycle := by
    exact pathWeight_removeCycle_decomp (V := V) (w := w)
      (pre := preL) (cycle := cycle) (suffix := suffix) (v := v)
      hpre_last hcyc hsuffix_ne hsuf_head

  -- Show that `π.vs` is exactly `preL ++ cycle.tail ++ suffix.tail`.
  have hfull : preL ++ cycle.tail ++ suffix.tail = π.vs := by
    -- Let d be the list starting at i0.
    let d : List V := π.vs.drop i0.val

    -- `d = cycle ++ d.drop (j0-i0+1)` by take/drop decomposition.
    have hd : d = cycle ++ d.drop (j0.val - i0.val + 1) := by
      simpa [d, cycle, List.take_append_drop]

    -- Identify the remainder `d.drop (j0-i0+1)` with `suffix.tail`.
    have hrem : d.drop (j0.val - i0.val + 1) = suffix.tail := by
      -- drop_drop: drop (j0-i0+1) after drop i0 is drop (i0 + (j0-i0+1))
      have : d.drop (j0.val - i0.val + 1) = π.vs.drop (i0.val + (j0.val - i0.val + 1)) := by
        simpa [d, List.drop_drop]
      -- i0 + (j0-i0+1) = j0+1
      have hi0le : i0.val ≤ j0.val := Nat.le_of_lt hi0j0
      have hadd : i0.val + (j0.val - i0.val + 1) = j0.val + 1 := by
        omega
      -- suffix.tail = drop (j0+1)
      have hsuf_tail : suffix.tail = π.vs.drop (j0.val + 1) := by
        -- suffix = drop j0
        show (π.vs.drop j0.val).tail = π.vs.drop (j0.val + 1)
        exact (drop_succ_eq_tail_drop (xs := π.vs) (n := j0.val)).symm
      -- finish
      simpa [this, hadd, hsuf_tail]

    -- Now `d = cycle ++ suffix.tail`.
    have hd' : d = cycle ++ suffix.tail := by
      simpa [hrem] using hd

    -- Also, `π.vs = preL ++ d.tail` using the split at i0+1.
    have hsplit : π.vs = preL ++ d.tail := by
      -- take_append_drop at i0+1
      have htake_drop : π.vs = π.vs.take (i0.val + 1) ++ π.vs.drop (i0.val + 1) :=
        (List.take_append_drop (i0.val + 1) π.vs).symm
      -- rewrite pieces
      -- drop (i0+1) = (drop i0).tail = d.tail
      have hdrop_tail : π.vs.drop (i0.val + 1) = d.tail := by
        show π.vs.drop (i0.val + 1) = (π.vs.drop i0.val).tail
        exact drop_succ_eq_tail_drop (xs := π.vs) (n := i0.val)
      simpa [preL, hdrop_tail, List.append_assoc] using htake_drop

    have hcycle_ne : cycle ≠ [] := by
      intro hc
      have : cycle.length = 0 := by simp [hc]
      omega

    have htail : d.tail = cycle.tail ++ suffix.tail := by
      rw [hd']
      exact tail_append_of_ne_nil (l₁ := cycle) (l₂ := suffix.tail) hcycle_ne

    calc
      preL ++ cycle.tail ++ suffix.tail
          = preL ++ (cycle.tail ++ suffix.tail) := by simp [List.append_assoc]
      _   = preL ++ d.tail := by simp [htail]
      _   = π.vs := by simpa [hsplit]

  have hcycle_nonneg : (0 : EReal) ≤ pathWeight (V := V) w cycle := by
    have hIsCycle : IsCycle (V := V) cycle := by
      refine ⟨hcycle_len, ?_⟩
      simpa [hcycle_head, hcycle_last]
    exact hnc cycle hIsCycle

  have hwt_le : wt (V := V) w π' ≤ wt (V := V) w π := by
    have hwtπ : wt (V := V) w π =
        pathWeight (V := V) w (preL ++ cycle.tail ++ suffix.tail) := by
      simp [wt, hfull]
    have hwtπ' : wt (V := V) w π' = pathWeight (V := V) w (preL ++ suffix.tail) := by
      simp [wt, π', updated]
    calc
      wt (V := V) w π'
          = pathWeight (V := V) w (preL ++ suffix.tail) := by
              simpa [hwtπ']
      _ ≤ pathWeight (V := V) w (preL ++ suffix.tail) + pathWeight (V := V) w cycle := by
              simpa using (le_add_of_nonneg_right hcycle_nonneg)
      _ = pathWeight (V := V) w (preL ++ cycle.tail ++ suffix.tail) := by
              simpa [hdecomp] using (Eq.symm hdecomp)
      _ = wt (V := V) w π := by
              simpa [hwtπ]
  simpa using hwt_le


/-!
## Corollary 8.1 (Path shortening to length < |V|)

Let `w : V × V → ℝ∞` be a weighted directed graph without negative cycles.
If `π` is a path from `x` to `y`, then there exists a path `π'` from `x` to `y` of length
**smaller than** `|V|` such that `wt(π') ≤ wt(π)`.

**Proof:** Strong induction on the length of `π`.
- If `len(π) < |V|`, take `π' = π`.
- If `len(π) ≥ |V|`, apply Lemma 8.1 to get `π''` with `len(π'') < len(π)` and `wt(π'') ≤ wt(π)`;
  then the inductive hypothesis gives `π'` with `len(π') < |V|` and `wt(π') ≤ wt(π'') ≤ wt(π)`.
-/

/-- **Corollary 8.1:** For any path `π` from `x` to `y`, there exists a path `π'` from `x` to `y`
    with `π'.length < |V|` and `wt(π') ≤ wt(π)`. -/
theorem shorten_corollary
  (w : V → V → EReal)
  (hnc : NoNegCycles (V := V) w)
  {x y : V} (π : Path (V := V) x y)
  : ∃ π' : Path (V := V) x y,
      π'.length < nV (V := V) ∧ wt (V := V) w π' ≤ wt (V := V) w π
:= by
  classical
  refine (Nat.strong_induction_on π.length (p := fun L =>
    ∀ (π : Path (V := V) x y), π.length = L →
      ∃ π' : Path (V := V) x y,
        π'.length < nV (V := V) ∧ wt (V := V) w π' ≤ wt (V := V) w π) ?_ ) π rfl
  intro L ih π hL
  subst hL
  by_cases hsmall : π.length < nV (V := V)
  · exact ⟨π, ⟨hsmall, le_rfl⟩⟩
  · have hge : π.length ≥ nV (V := V) := Nat.le_of_not_lt hsmall
    rcases shorten (V := V) (w := w) hnc (π := π) hge with ⟨π1, ⟨hlt, hwt⟩⟩
    have hrec := ih π1.length (by simpa using hlt) π1 rfl
    rcases hrec with ⟨π2, ⟨hlen2, hwt2⟩⟩
    exact ⟨π2, ⟨hlen2, le_trans hwt2 hwt⟩⟩

end FloydWarshall
