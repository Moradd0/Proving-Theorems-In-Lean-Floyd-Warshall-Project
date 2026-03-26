import FloydWarshall.Definitions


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
## Weight lemmas used across the project

This file collects the “plumbing” lemmas that make later proofs readable:
how path weights behave under list-joining, and how to account for removing a
cycle segment from a path.
-/

/-- Join two lists, dropping the head of the second list (to avoid duplicating the join vertex). -/
def joinLists (vs₁ vs₂ : List V) : List V :=
  vs₁ ++ vs₂.tail

/-- Join lemma:


If `vs₂` is nonempty and the last vertex of `vs₁` equals the head of `vs₂`,
then:

`weight(joinLists vs₁ vs₂) = weight(vs₁) + weight(vs₂)`.

This is the “algebra engine” behind both `shorten` and Floyd–Warshall.
-/

theorem pathWeight_join
  (w : V → V → EReal)
  (vs₁ vs₂ : List V)
  (h₂ : vs₂ ≠ [])
  (hmeet : vs₁.getLast? = vs₂.head?)
  : pathWeight w (joinLists vs₁ vs₂)
    = pathWeight w vs₁ + pathWeight w vs₂
:= by
  classical
  cases vs₁ with
  | nil =>
      cases vs₂ with
      | nil =>
          cases h₂ rfl
      | cons b t =>
          have : (none : Option V) = some b := by
            simpa using hmeet
          cases this
  | cons a vs₁ =>
      cases vs₁ with
      | nil =>
          cases vs₂ with
          | nil =>
              cases h₂ rfl
          | cons b t =>
              have hb : b = a := by simpa using hmeet.symm
              subst hb
              simp [joinLists, pathWeight]
      | cons b t =>
          have ih :
              pathWeight w (joinLists (b :: t) vs₂)
                = pathWeight w (b :: t) + pathWeight w vs₂ := by
            have hmeet' : (b :: t).getLast? = vs₂.head? := by simpa using hmeet
            exact pathWeight_join (w := w) (vs₁ := (b :: t)) (vs₂ := vs₂) h₂ hmeet'

          calc
            pathWeight w (joinLists (a :: b :: t) vs₂)
                = w a b + pathWeight w (joinLists (b :: t) vs₂) := by
                    simp [joinLists, pathWeight, List.cons_append]
            _   = w a b + (pathWeight w (b :: t) + pathWeight w vs₂) := by
                    simp [ih]
            _   = (w a b + pathWeight w (b :: t)) + pathWeight w vs₂ := by
                    ac_rfl
            _   = pathWeight w (a :: b :: t) + pathWeight w vs₂ := by
                    simp [pathWeight]

/-!
## Removing a cycle: accounting identity

When you split a path-list into:

`full = prefix ++ cycle.tail ++ suffix.tail`

with `cycle` starting and ending at the same vertex `v`, you can express the
weight of `full` as the weight of the “cycle-removed” list plus the weight of
the cycle itself. This is the bookkeeping step behind the shortening argument.
-/

/-- A “cycle at vertex v” is a list starting at v, ending at v, with length ≥ 2. -/
def IsCycleAt (v : V) (cycle : List V) : Prop :=
  cycle.length ≥ 2 ∧ cycle.head? = some v ∧ cycle.getLast? = some v

/-- If a list has length ≥ 2 then its tail is nonempty. -/
lemma tail_ne_nil_of_length_ge2 {xs : List V} (h : xs.length ≥ 2) : xs.tail ≠ [] := by
  cases xs with
  | nil =>
      simp at h
  | cons a xs =>
      cases xs with
      | nil =>
          simp at h
      | cons b t =>
          simp

/-- If a list has length ≥ 2, then `getLast? xs.tail = getLast? xs`. -/
lemma getLast?_tail_eq_getLast? {xs : List V} (h : xs.length ≥ 2) :
    xs.tail.getLast? = xs.getLast? := by
  cases xs with
  | nil =>
      simp at h
  | cons a xs =>
      cases xs with
      | nil =>
          simp at h
      | cons b t =>
          simp

/-- If `l₂` is nonempty, then `(l₁ ++ l₂).getLast? = l₂.getLast?`. -/
lemma getLast?_append_right {l₁ l₂ : List V} (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  cases l₂ with
  | nil =>
      cases h₂ rfl
  | cons a t =>
  induction l₁ with
      | nil =>
          simp
      | cons x xs ih =>
          simp [List.cons_append, List.getLast?, ih]

namespace Path

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Join path from x to v with path from v to y (meeting at v). -/
def join {x v y : V} (π₁ : Path (V := V) x v) (π₂ : Path (V := V) v y) : Path (V := V) x y where
  vs := joinLists π₁.vs π₂.vs
  head_eq := by
    unfold joinLists
    cases h₁ : π₁.vs with
    | nil => exact False.elim ((Path.nonempty_explicit π₁) h₁)
    | cons a t =>
      exact (show (a :: (t ++ π₂.vs.tail)).head? = (a::t).head? from rfl).trans
        ((congr_arg (·.head?) h₁.symm).trans π₁.head_eq)
  last_eq := by
    simp only [joinLists]
    have h₂ : π₂.vs ≠ [] := Path.nonempty_explicit π₂
    by_cases hlen : π₂.vs.length ≥ 2
    · have ht : π₂.vs.tail ≠ [] := tail_ne_nil_of_length_ge2 hlen
      rw [getLast?_append_right (l₁ := π₁.vs) (l₂ := π₂.vs.tail) ht]
      rw [getLast?_tail_eq_getLast? (xs := π₂.vs) hlen]
      exact π₂.last_eq
    · have hlen' : π₂.vs.length = 1 := Nat.le_antisymm (by omega) (List.length_pos_of_ne_nil (Path.nonempty_explicit π₂))
      match h₂ : π₂.vs with
      | [] => exact False.elim ((Path.nonempty_explicit π₂) h₂)
      | a :: t =>
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [h₂] at hlen'; simp only [List.length_cons] at hlen'; omega)
        rw [ht] at h₂; rw [ht]; simp only [List.getLast?, List.tail_cons, List.append_nil]
        have ha : a = y := (Option.some_inj.mp (π₂.last_eq.symm.trans (by rw [h₂]; rfl))).symm
        have hav : a = v := (Option.some_inj.mp (π₂.head_eq.symm.trans (by rw [h₂]; rfl))).symm
        exact π₁.last_eq.trans (congr_arg Option.some (hav.symm.trans ha))

@[simp] lemma join_vs {x v y : V} (π₁ : Path (V := V) x v) (π₂ : Path (V := V) v y) :
    (Path.join π₁ π₂).vs = joinLists π₁.vs π₂.vs := rfl

lemma join_weight (w : V → V → EReal) {x v y : V} (π₁ : Path (V := V) x v) (π₂ : Path (V := V) v y) :
    wt (V := V) w (Path.join π₁ π₂) = wt (V := V) w π₁ + wt (V := V) w π₂ := by
  simp only [wt, join_vs]
  exact pathWeight_join w π₁.vs π₂.vs (Path.nonempty_explicit π₂) (π₁.last_eq.trans π₂.head_eq.symm)

end Path

/-- Dropping elements from the front of a list (without dropping everything) does not change `getLast?`. -/
lemma getLast?_drop_of_ne_nil {xs : List V} (n : Nat) (h : xs.drop n ≠ []) :
    (xs.drop n).getLast? = xs.getLast? := by
  induction xs generalizing n with
  | nil =>
      cases h (by simp)
  | cons a t ih =>
      cases n with
      | zero =>
          simp
      | succ n =>
          have ht : t.drop n ≠ [] := by simpa using h
          have ht_ne : t ≠ [] := by
            cases t with
            | nil =>
                cases ht (by simp)
            | cons b t' =>
                simp
          have hlast_cons : (a :: t).getLast? = t.getLast? := by
            cases t with
            | nil =>
                cases ht_ne rfl
            | cons b t' =>
                simp
          have ih' : (t.drop n).getLast? = t.getLast? := ih (n := n) ht
          simpa [List.drop, hlast_cons] using ih'

/-- The last element of `take (k+1)` is the element at index `k` (when `k < xs.length`). -/
lemma getLast?_take_succ_get {xs : List V} (k : Nat) (hk : k < xs.length) :
    (xs.take (Nat.succ k)).getLast? = some (xs.get ⟨k, hk⟩) := by
  induction xs generalizing k with
  | nil =>
      cases hk
  | cons a t ih =>
      cases k with
      | zero =>
          simp
      | succ k =>
          have hk' : k < t.length := by simpa [List.length] using hk
          have htake_ne : t.take (Nat.succ k) ≠ [] := by
            cases t with
            | nil =>
                cases hk'
            | cons b t' =>
                simp
          cases ht : t.take (Nat.succ k) with
          | nil =>
              cases htake_ne (by simpa [ht])
          | cons b u =>
              have : (t.take (Nat.succ k)).getLast? = some (t.get ⟨k, hk'⟩) := ih (k := k) hk'
              simpa [List.take, ht, List.get, this]

/-- Dropping `n+1` elements is the same as taking the tail after dropping `n`. -/
lemma drop_succ_eq_tail_drop (xs : List V) (n : Nat) :
    xs.drop (n + 1) = (xs.drop n).tail := by
  induction xs generalizing n with
  | nil =>
      simp
  | cons a t ih =>
      cases n with
      | zero =>
          simp
      | succ n =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (ih (n := n))

/-- If `l₁` is nonempty, then `(l₁ ++ l₂).tail = l₁.tail ++ l₂`. -/
lemma tail_append_of_ne_nil {l₁ l₂ : List V} (h : l₁ ≠ []) :
    (l₁ ++ l₂).tail = l₁.tail ++ l₂ := by
  cases l₁ with
  | nil =>
      cases h rfl
  | cons a t =>
      simp

/-- If `k < (xs.drop n).length` then the shifted index `k + n` is still within `xs`. -/
lemma lt_length_of_lt_length_drop (xs : List V) (n k : Nat)
    (hk : k < (xs.drop n).length) : k + n < xs.length := by
  have hk' : k < xs.length - n := by
    simpa [List.length_drop] using hk
  have hnle : n ≤ xs.length := by
    have hpos : 0 < xs.length - n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk'
    exact Nat.le_of_lt ((Nat.sub_pos_iff_lt).1 hpos)
  have hkadd : k + n < (xs.length - n) + n := Nat.add_lt_add_right hk' n
  simpa [Nat.sub_add_cancel hnle, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkadd

/-- `get` on `drop` corresponds to shifting the index by the amount dropped. -/
lemma get_drop_add (xs : List V) (n k : Nat)
    (hk : k < (xs.drop n).length) :
    (xs.drop n).get ⟨k, hk⟩ =
      xs.get ⟨k + n, lt_length_of_lt_length_drop (xs := xs) (n := n) (k := k) hk⟩ := by
  induction n generalizing xs with
  | zero =>
      simp [lt_length_of_lt_length_drop] at *
  | succ n ih =>
      cases xs with
      | nil =>
          simp at hk
      | cons a t =>
          have hk' : k < (t.drop n).length := by
            simpa [List.drop] using hk
          have hrec :
              (t.drop n).get ⟨k, hk'⟩ =
                t.get ⟨k + n, lt_length_of_lt_length_drop (xs := t) (n := n) (k := k) hk'⟩ :=
            ih (xs := t) (hk := hk')
          have hcons :
              (a :: t).get ⟨k + (n + 1), lt_length_of_lt_length_drop (xs := a :: t) (n := n + 1) (k := k) hk⟩
                =
              t.get ⟨k + n, lt_length_of_lt_length_drop (xs := t) (n := n) (k := k) hk'⟩ := by
            simp [List.get, Nat.add_assoc]
          simpa [List.drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (hrec.trans hcons.symm)

/-- Compatibility: some mathlib versions do not provide `List.get_drop`.
This lemma gives the expected statement, proved via `get_drop_add`. -/
theorem List.get_drop (l : List V) (n : Nat) (i : Fin (l.drop n).length) :
    (l.drop n).get i = l.get ⟨i.1 + n, lt_length_of_lt_length_drop (xs := l) (n := n) (k := i.1) i.2⟩ := by
  simpa [i.eta] using (get_drop_add (xs := l) (n := n) (k := i.1) (hk := i.2))

/-- List.get depends only on the index value, not the proof. -/
lemma List.get_congr_fin (l : List V) (i j : Fin l.length) (h : i.1 = j.1) :
    l.get i = l.get j := by
  congr 1
  exact Fin.ext h

/-- Index in left part of append: `(l₁ ++ l₂).get i = l₁.get i` when `i < l₁.length`. -/
theorem List.get_append_left (l₁ l₂ : List V) (i : Fin l₁.length) (hb : i.1 < (l₁ ++ l₂).length) :
    (l₁ ++ l₂).get ⟨i.1, hb⟩ = l₁.get i := by
  induction l₁ with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    match i with
    | ⟨0, _⟩ => simp [List.get, List.cons_append]
    | ⟨i'+1, hi'⟩ =>
      have hi'' : i' < t.length := Nat.lt_of_succ_lt_succ hi'
      let i'' : Fin t.length := ⟨i', hi''⟩
      have hb' : i' < (t ++ l₂).length := by rw [List.length_append]; exact Nat.lt_add_right l₂.length hi''
      simp only [List.cons_append, List.get]
      exact ih i'' hb'

/-- `(l.take n).length ≤ l.length`. -/
lemma List.length_take_le (l : List V) (n : Nat) : (l.take n).length ≤ l.length := by
  rw [List.length_take]; exact Nat.min_le_right n l.length

/-- Element of `take n` at index `i` equals element of list at same index. -/
lemma List.get_take (l : List V) (n : Nat) (i : Fin (l.take n).length) :
    (l.take n).get i = l.get ⟨i.1, Nat.lt_of_lt_of_le i.2 (List.length_take_le l n)⟩ := by
  induction l with
  | nil =>
    have h : (([] : List V).take n).length = 0 := by simp
    exact Fin.elim0 (h.symm ▸ i)
  | cons a t ih =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      cases i with
      | mk i hi =>
        by_cases hi' : i = 0
        · subst hi'; simp [List.get, List.take]
        · have hpos : 0 < i := Nat.pos_of_ne_zero hi'
          have htail : i - 1 < (t.take n).length := by
            have : (a :: t).take (n + 1) = a :: t.take n := rfl
            rw [this] at hi
            simp only [List.length_cons] at hi
            omega
          have htail' : i - 1 < (t.take (n + 1)).length := by
            rw [List.length_take] at htail ⊢
            exact Nat.lt_of_lt_of_le htail
              (Nat.le_min_of_le_of_le
                (Nat.le_trans (Nat.min_le_left n t.length) (Nat.le_succ n))
                (Nat.min_le_right n t.length))
          have htail_t : i - 1 < t.length := Nat.lt_of_lt_of_le htail (List.length_take_le t n)
          have lhs_eq : (a :: List.take n t).get ⟨i, hi⟩ = (List.take n t).get ⟨i - 1, htail⟩ := by
            have val_eq : i = (i - 1) + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
            have idx_eq : (⟨i, hi⟩ : Fin (a :: List.take n t).length) =
                ⟨(i - 1) + 1, val_eq.symm ▸ hi⟩ := Fin.ext val_eq
            rw [idx_eq]
            exact List.getElem_cons_succ a (List.take n t) (⟨i - 1, htail⟩ : Fin (List.take n t).length)
              (by simp only [Fin.val_mk]; rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]; have e : (a::t).take (n+1) = a::List.take n t := rfl; rw [e] at hi; exact hi)
          have rhs_eq : (a :: t).get ⟨i, Nat.lt_of_lt_of_le hi (List.length_take_le (a :: t) (n + 1))⟩ =
              t.get ⟨i - 1, htail_t⟩ := by
            have val_eq : i = (i - 1) + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
            have hi'' := Nat.lt_of_lt_of_le hi (List.length_take_le (a :: t) (n + 1))
            have idx_eq : (⟨i, hi''⟩ : Fin (a :: t).length) =
                ⟨(i - 1) + 1, val_eq.symm ▸ hi''⟩ := Fin.ext val_eq
            rw [idx_eq]
            exact List.getElem_cons_succ a t (⟨i - 1, htail_t⟩ : Fin t.length) (by simp only [Fin.val_mk]; rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]; exact hi'')
          simp only [List.take] at ⊢
          rw [lhs_eq, rhs_eq]
          exact (List.get_take t n ⟨i - 1, htail⟩).trans
            (List.get_congr_fin t ⟨i - 1, Nat.lt_of_lt_of_le htail (List.length_take_le t n)⟩ ⟨i - 1, htail_t⟩ rfl)

/-- Dropping the first list from an append yields the second list. -/
lemma List.drop_length_append (l₁ l₂ : List V) :
    (l₁ ++ l₂).drop l₁.length = l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.length_cons, List.drop]
    exact ih

/-- Index in right part of append: when `l₁.length ≤ i`, `(l₁ ++ l₂).get i = l₂.get (i - l₁.length)`. -/
theorem List.get_append_right (l₁ l₂ : List V) (i : Fin (l₁ ++ l₂).length)
    (h : l₁.length ≤ i.1) (hlen : i.1 - l₁.length < l₂.length) :
    (l₁ ++ l₂).get i = l₂.get ⟨i.1 - l₁.length, hlen⟩ := by
  have hdrop : (l₁ ++ l₂).drop l₁.length = l₂ := List.drop_length_append l₁ l₂
  have hlen_append : (l₁ ++ l₂).length = l₁.length + l₂.length := by simp only [List.length_append]
  have hbound : i.1 < l₁.length + l₂.length := Nat.lt_of_lt_of_eq i.2 hlen_append
  have hlen_drop : i.1 - l₁.length < ((l₁ ++ l₂).drop l₁.length).length := by rw [hdrop]; exact hlen
  have hcast : (i.1 - l₁.length) + l₁.length < (l₁ ++ l₂).length :=
    lt_of_eq_of_lt (Nat.sub_add_cancel h) i.2
  have step1 : (l₁ ++ l₂).get i = (l₁ ++ l₂).get ⟨(i.1 - l₁.length) + l₁.length, hcast⟩ :=
    List.get_congr_fin _ _ _ (Nat.sub_add_cancel h).symm
  have step2 : (l₁ ++ l₂).get ⟨(i.1 - l₁.length) + l₁.length, hcast⟩ =
      ((l₁ ++ l₂).drop l₁.length).get ⟨i.1 - l₁.length, hlen_drop⟩ :=
    (List.get_drop (l₁ ++ l₂) l₁.length ⟨i.1 - l₁.length, hlen_drop⟩).symm
  rw [step1, step2]
  have hlen_eq : ((l₁ ++ l₂).drop l₁.length).length = l₂.length := congr_arg (·.length) hdrop
  have hlen_drop' : i.1 - l₁.length < ((l₁ ++ l₂).drop l₁.length).length :=
    (congr_arg (fun n => i.1 - l₁.length < n) hlen_eq.symm) ▸ hlen
  trans ((l₁ ++ l₂).drop l₁.length).get ⟨i.1 - l₁.length, hlen_drop'⟩
  · exact List.get_congr_fin _ ⟨i.1 - l₁.length, hlen_drop⟩ ⟨i.1 - l₁.length, hlen_drop'⟩ rfl
  · -- (drop...) = l₂, so we need (drop...).get ⟨..., hlen_drop'⟩ = l₂.get ⟨..., hlen⟩; avoid rw in index by subst
    have hget_same (L : List V) (hL : L = l₂) (p : i.1 - l₁.length < L.length) :
        L.get ⟨i.1 - l₁.length, p⟩ = l₂.get ⟨i.1 - l₁.length, hlen⟩ := by
      subst hL; exact List.get_congr_fin L ⟨i.1 - l₁.length, p⟩ ⟨i.1 - l₁.length, hlen⟩ rfl
    exact hget_same ((l₁ ++ l₂).drop l₁.length) hdrop hlen_drop'

/-- When two lists are equal, get at cast index agrees. -/
lemma List.get_of_eq (L L' : List V) (h : L = L') (i : Fin L.length) :
    L.get i = L'.get (Fin.cast (congr_arg List.length h) i) := by
  subst h; simp

/--
**Main Step 4B lemma (the one we’ll use in `shorten` and Floyd–Warshall):**

Assume we have:
- `prefix` ends at `v`
- `cycle` is a nontrivial cycle at `v` (starts at `v`, ends at `v`)
- `suffix` starts at `v` (and is nonempty)

Define:
  full    := prefix ++ cycle.tail ++ suffix.tail
  removed := prefix ++ suffix.tail
-- a b c d e f g c m n
Then:

  weight(full) = weight(removed) + weight(cycle)

This is the clean “remove a cycle” decomposition.
-/
theorem pathWeight_removeCycle_decomp
  (w : V → V → EReal)
  (pre cycle suffix : List V)
  (v : V)
  (hpre_last : pre.getLast? = some v)
  (hcyc : IsCycleAt v cycle)
  (hsuf_ne : suffix ≠ [])
  (hsuf_head : suffix.head? = some v)
  : pathWeight (V := V) w (pre ++ cycle.tail ++ suffix.tail)
    = pathWeight (V := V) w (pre ++ suffix.tail) + pathWeight (V := V) w cycle := by
  -- unpack cycle facts
  rcases hcyc with ⟨hcyc_len, hcyc_head, hcyc_last⟩
  have hcyc_ne : cycle ≠ [] := by
    -- length ≥ 2 implies nonempty
    intro hc
    simp [hc] at hcyc_len
  have hcyc_tail_ne : cycle.tail ≠ [] := tail_ne_nil_of_length_ge2 hcyc_len

  have hmeet₁ : pre.getLast? = cycle.head? := by
    simpa [hcyc_head] using hpre_last
  have hjoin₁ :
      pathWeight (V := V) w (joinLists pre cycle)
        = pathWeight (V := V) w pre + pathWeight (V := V) w cycle :=
    pathWeight_join (w := w) pre cycle hcyc_ne hmeet₁

  have h₁ :
      pathWeight (V := V) w (pre ++ cycle.tail)
        = pathWeight (V := V) w pre + pathWeight (V := V) w cycle := by
    simpa [joinLists] using hjoin₁

  have hlast_pre_cycle :
      (pre ++ cycle.tail).getLast? = some v := by
    have : (pre ++ cycle.tail).getLast? = cycle.tail.getLast? :=
      getLast?_append_right (l₁ := pre) (l₂ := cycle.tail) hcyc_tail_ne
    have : cycle.tail.getLast? = cycle.getLast? :=
      getLast?_tail_eq_getLast? (xs := cycle) hcyc_len
    calc
      (pre ++ cycle.tail).getLast?
          = cycle.tail.getLast? := by
              exact getLast?_append_right (l₁ := pre) (l₂ := cycle.tail) hcyc_tail_ne
      _ = cycle.getLast? := by
              exact getLast?_tail_eq_getLast? (xs := cycle) hcyc_len
      _ = some v := by
              simpa [hcyc_last]

  have hmeet₂ : (pre ++ cycle.tail).getLast? = suffix.head? := by
    simpa [hsuf_head] using hlast_pre_cycle
  have hjoin₂ :
      pathWeight (V := V) w (joinLists (pre ++ cycle.tail) suffix)
        = pathWeight (V := V) w (pre ++ cycle.tail) + pathWeight (V := V) w suffix :=
    pathWeight_join (w := w) (pre ++ cycle.tail) suffix hsuf_ne hmeet₂

  have h₂ :
      pathWeight (V := V) w (pre ++ cycle.tail ++ suffix.tail)
        = pathWeight (V := V) w (pre ++ cycle.tail) + pathWeight (V := V) w suffix := by
    simpa [joinLists, List.append_assoc] using hjoin₂

  have hmeet₃ : pre.getLast? = suffix.head? := by
    simpa [hsuf_head] using hpre_last
  have hjoin₃ :
      pathWeight (V := V) w (joinLists pre suffix)
        = pathWeight (V := V) w pre + pathWeight (V := V) w suffix :=
    pathWeight_join (w := w) pre suffix hsuf_ne hmeet₃

  have h₃ :
      pathWeight (V := V) w (pre ++ suffix.tail)
        = pathWeight (V := V) w pre + pathWeight (V := V) w suffix := by
    simpa [joinLists] using hjoin₃

  calc
    pathWeight (V := V) w (pre ++ cycle.tail ++ suffix.tail)
        = pathWeight (V := V) w (pre ++ cycle.tail) + pathWeight (V := V) w suffix := by
            simpa using h₂
    _   = (pathWeight (V := V) w pre + pathWeight (V := V) w cycle) + pathWeight (V := V) w suffix := by
            simp [h₁]
    _   = pathWeight (V := V) w pre + (pathWeight (V := V) w cycle + pathWeight (V := V) w suffix) := by
            simp [add_assoc]
    _   = pathWeight (V := V) w pre + (pathWeight (V := V) w suffix + pathWeight (V := V) w cycle) := by
            simpa [add_assoc, add_comm, add_left_comm]
    _   = (pathWeight (V := V) w pre + pathWeight (V := V) w suffix) + pathWeight (V := V) w cycle := by
            simp [add_assoc]
    _   = pathWeight (V := V) w (pre ++ suffix.tail) + pathWeight (V := V) w cycle := by
            simp [h₃]

lemma List.head?_take_succ_of_ne_nil {α : Type*} (l : List α) (k : ℕ) (h : l ≠ []) :
  (l.take (k + 1)).head? = l.head? := by
  obtain ⟨a, t, heq⟩ := List.exists_cons_of_ne_nil h
  rw [heq]; simp only [List.take, List.head?]


/-
Helper lemma: converting `(π.length ≥ nV)` into a statement about list length.

`Path.length` is `vs.length - 1`. If `vs.length - 1 ≥ nV`, then `vs.length > nV`.
-/
lemma long_path_list_length
  {x y : V} (π : Path (V := V) x y)
  (hlen : π.length ≥ nV (V := V))
  : nV (V := V) < π.vs.length
:= by
  unfold Path.length at hlen
  have hne : π.vs ≠ [] := Path.nonempty_explicit (π := π)
  have hpos : 1 ≤ π.vs.length := Nat.succ_le_iff.mpr (List.length_pos_of_ne_nil hne)

  have hle : nV (V := V) + 1 ≤ π.vs.length := by
    have hle' : nV (V := V) ≤ π.vs.length - 1 := hlen
    have := Nat.succ_le_succ hle'
    simpa [Nat.sub_add_cancel hpos] using this

  exact (Nat.lt_iff_add_one_le).2 hle

end FloydWarshall
