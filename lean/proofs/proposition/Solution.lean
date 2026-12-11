import Target

private theorem closure_indecomposables (T : AddSubmonoid ℕ) :
    AddSubmonoid.closure (indecomp T) = T := by
  refine AddSubmonoid.closure_eq_of_le (fun _ hx => hx.1) ?_
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hzero : x = 0
    · subst x
      exact (AddSubmonoid.closure (indecomp T)).zero_mem
    have hpos : 0 < x := Nat.pos_of_ne_zero hzero
    by_cases hx' : x ∈ indecomp T
    · exact AddSubmonoid.subset_closure hx'
    · have hsplit : ∃ a b, a ∈ T ∧ b ∈ T ∧ 0 < a ∧ 0 < b ∧ a + b = x := by
        by_contra h
        exact hx' ⟨hx, hpos, h⟩
      obtain ⟨a, b, ha, hb, hapos, hbpos, rfl⟩ := hsplit
      exact add_mem (ih a (by omega) ha) (ih b (by omega) hb)

private theorem indecomposables_subset_generators {T : AddSubmonoid ℕ} {G : Set ℕ}
    (hG : AddSubmonoid.closure G = T) :
    indecomp T ⊆ G := by
  intro x hx
  have hclosure : x ∈ AddSubmonoid.closure G := hG.symm ▸ hx.1
  refine AddSubmonoid.closure_induction
    (motive := fun n _ => n ∈ indecomp T → n ∈ G) (fun n hn _ => hn) ?_ ?_ hclosure hx
  · intro h
    exact (Nat.lt_irrefl 0 h.2.1).elim
  · intro a b ha hb iha ihb hab
    by_cases ha0 : a = 0
    · subst a
      simpa using ihb (by simpa using hab)
    by_cases hb0 : b = 0
    · subst b
      simpa using iha (by simpa using hab)
    exact (hab.2.2 ⟨a, b, hG ▸ ha, hG ▸ hb, Nat.pos_of_ne_zero ha0,
      Nat.pos_of_ne_zero hb0, rfl⟩).elim

theorem wishpool_solution : wishpool_target_prop := by
  intro T _ c m hc hm
  have htail : ∀ x, c ≤ x → x ∈ T := hc.1
  obtain ⟨hmT, hmpos⟩ := hm.1
  have hmInd : m ∈ indecomp T := by
    refine ⟨hmT, hmpos, ?_⟩
    rintro ⟨a, b, ha, _, hapo, hbpo, hab⟩
    have hma : m ≤ a := hm.2 ⟨ha, hapo⟩
    omega
  have hbound : ∀ h ∈ indecomp T, h ≤ max m (c + m - 1) := by
    intro h hh
    by_contra! hlarge
    have hm_lt : m < h := lt_of_le_of_lt (le_max_left _ _) hlarge
    have hcm_lt : c + m - 1 < h := lt_of_le_of_lt (le_max_right _ _) hlarge
    exact hh.2.2 ⟨m, h - m, hmT, htail _ (by omega), hmpos, by omega, by omega⟩
  have hfinite : (indecomp T).Finite :=
    ((Finset.Iic (max m (c + m - 1))).finite_toSet).subset
      (fun h hh => Finset.mem_Iic.mpr (hbound h hh))
  have hgen := closure_indecomposables T
  refine ⟨hgen, fun G _ hG => indecomposables_subset_generators hG,
    hfinite, ⟨m, hmInd⟩, ?_, hbound⟩
  intro d hd
  have hdiv : ∀ x ∈ T, d ∣ x := by
    intro x hx
    have hclosure : x ∈ AddSubmonoid.closure (indecomp T) := hgen.symm ▸ hx
    exact AddSubmonoid.closure_induction (motive := fun n _ => d ∣ n) hd (dvd_zero d)
      (fun _ _ _ _ ha hb => dvd_add ha hb) hclosure
  have hc1 := hdiv (c + 1) (htail _ (by omega))
  have hc2 := hdiv (c + 2) (htail _ (by omega))
  have hone : d ∣ 1 := by
    have hdiff := Nat.dvd_sub hc2 hc1
    have heq : c + 2 - (c + 1) = 1 := by omega
    simpa only [heq] using hdiff
  exact Nat.dvd_one.mp hone
