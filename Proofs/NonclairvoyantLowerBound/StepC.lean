import Proofs.NonclairvoyantLowerBound.Steps

/-!
# Step C, later rounds

`stepC2` (C2): while `s` is cached, force a hole outside `H` other than `q`.
`stepC1` (C3, C4): when the request at `s` arrives, force `q` if its old request
is still outstanding, and end Step C.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- `γ = 0` if no page of `H` is cached and every support has two pages. -/
theorem not_gamma_of_card {H C W : Finset Page} {D : Page → Shape Page}
    (hHW : Disjoint H W) (hcard : ∀ z ∈ C, 2 ≤ (D z).support.card) : ¬ Gamma H C W D := by
  rintro (h | ⟨z, hz, he⟩ | ⟨s, hs, x, hx, -⟩ | ⟨s, x, hC, hx⟩)
  · obtain ⟨x, hx⟩ := h
    exact Finset.disjoint_left.mp hHW (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  · exact Shape.not_isEmpty_of_nonempty
      (Finset.card_pos.mp (by have := hcard z hz; omega)) he
  · exact Shape.not_isSingle_of_card (hcard s hs) hx
  · exact Shape.not_isSingle_of_card (hcard s (by rw [hC]; exact Finset.mem_singleton_self s)) hx

/-- **Step C, a round in which the algorithm still holds `s`.** -/
theorem stepC2 {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) {a s q : Page} {debt dirty : Bool}
    (hmode : run.mode = .stepC a s q debt dirty) (hsW : s ∈ run.W) :
    ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  classical
  have inv := run.invC hmode
  -- a hole outside `H` other than `q`
  obtain ⟨p, hpX, hpq⟩ : ∃ p ∈ (S.V \ run.W) \ run.H, p ≠ q := by
    have h1 : ((S.V \ run.W) ∩ run.H) ⊆ run.H.erase s := by
      intro x hx
      obtain ⟨hxV, hxH⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxV).2 (h ▸ hsW), hxH⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem inv.s_mem, inv.H_card] at h2
    have h3 := Finset.card_sdiff_add_card_inter (S.V \ run.W) run.H
    rw [run.card_holes] at h3
    have h4 : 1 ≤ (((S.V \ run.W) \ run.H).erase q).card := by
      have := Finset.pred_card_le_card_erase (s := (S.V \ run.W) \ run.H) (a := q)
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h4
    exact ⟨p, Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  obtain ⟨hp, hpH⟩ := Finset.mem_sdiff.mp hpX
  obtain ⟨st⟩ := round nonclairvoyant run (some p) fun p' hp' => by
    cases Option.some.inj hp'
    exact hp
  have hpF : p ∈ st.F := st.forced p rfl
  set E := st.F ∩ run.H.erase s with hE
  set debt' : Bool := debt && decide (q ∉ st.F) with hdebt'
  set dirty' : Bool := dirty || decide E.Nonempty with hdirty'
  have hqC' : q ∈ run.C.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, inv.q_C⟩
  have hqset : ∀ x, x ∈ qset q debt' → x ∈ qset q debt := by
    intro x hx
    unfold qset at hx ⊢
    cases debt
    · simp [hdebt'] at hx
    · by_cases hqF : q ∈ st.F
      · simp [hdebt', hqF] at hx
      · simpa [hdebt', hqF] using hx
  have howed : debt' = true → q ∉ st.W ∪ st.needy := by
    intro h
    have h' : debt = true ∧ q ∉ st.F := by simpa [hdebt'] using h
    exact st.hole_stays (inv.owed h'.1).1 h'.2
  have hEe : dirty' = false → E = ∅ := by
    intro h
    exact (by simpa [hdirty'] using h : dirty = false ∧ E = ∅).2
  refine st.toRun run.H (run.C.erase p) (fun z => (run.D z).eraseSet E) run.B
    (.stepC a s q debt' dirty')
    { H_sub := inv.H_sub
      H_card := inv.H_card
      s_mem := inv.s_mem
      a_mem := inv.a_mem
      a_not := inv.a_not
      q_mem := inv.q_mem
      q_not := inv.q_not
      a_ne_q := inv.a_ne_q
      C_sub := (Finset.erase_subset _ _).trans inv.C_sub
      q_C := hqC'
      wf := fun z hz => (inv.wf z (Finset.mem_of_mem_erase hz)).eraseSet E
      supp := fun z hz => (Shape.support_eraseSet _ _).trans
        (Finset.sdiff_subset.trans (inv.supp z (Finset.mem_of_mem_erase hz)))
      supp_q := (Shape.support_eraseSet _ _).trans (Finset.sdiff_subset.trans inv.supp_q)
      clean := ?_
      tidy := ?_
      owed := fun h => by
        have := howed h
        exact ⟨fun h' => this (Finset.mem_union_left _ h'),
          fun h' => this (Finset.mem_union_right _ h')⟩
      upper := ?_
      lower := ?_ } ?_ ?_
  · intro z hz
    have hz' := Finset.mem_of_mem_erase hz
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨hxs, hxsupp⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxsupp, hxE⟩ := Finset.mem_sdiff.mp (Shape.support_eraseSet _ _ hxsupp)
    have hxH := inv.supp z hz' hxsupp
    have hxF : x ∉ st.F := fun h => hxE (Finset.mem_inter.mpr ⟨h, Finset.mem_erase.mpr ⟨hxs, hxH⟩⟩)
    have hxW : x ∉ run.W := fun h => Finset.disjoint_left.mp (inv.clean z hz')
      (Finset.mem_erase.mpr ⟨hxs, hxsupp⟩) (Finset.mem_union_left _ h)
    exact st.hole_stays hxW hxF
  · intro hd
    have hd0 : dirty = false := (by simpa [hdirty'] using hd : dirty = false ∧ E = ∅).1
    have hE0 := hEe hd
    obtain ⟨t1, t2, t3, t4⟩ := inv.tidy hd0
    have hD : ∀ z, (run.D z).eraseSet E = run.D z := fun z => by rw [hE0, Shape.eraseSet_empty]
    simp only [hD]
    refine ⟨fun z hz => t1 z (Finset.mem_of_mem_erase hz), t2,
      fun h => t3 (Finset.mem_of_mem_erase h), ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxW
    have hxF : x ∉ st.F := fun h => by
      have : x ∈ E := Finset.mem_inter.mpr ⟨h, hx⟩
      rw [hE0] at this
      exact Finset.notMem_empty x this
    exact st.hole_stays (Finset.disjoint_left.mp t4 hx) hxF (Finset.mem_union_left _ hxW)
  · intro z hz T hT
    have hz' := Finset.mem_of_mem_erase hz
    have hzp : z ≠ p := Finset.ne_of_mem_erase hz
    have hT' : T = ∅ ∨ ((run.D z).Mem T ∧ s ∉ T) :=
      hT.imp_right fun h => ⟨(Shape.mem_eraseSet.mp h.1).1, h.2⟩
    refine st.stay ?_ ?_ ?_ (inv.upper z hz' T hT')
    · intro x hx
      left
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hqset x h)
    · intro p' hp'
      cases Option.some.inj hp'
      left
      simp [Ne.symm hzp, hpH]
    · intro x hx hxT
      exfalso
      rcases Finset.mem_union.mp hxT with h | h
      · rcases hT' with rfl | ⟨hm, hsT⟩
        · simp at h
        · have hxs : x ≠ s := fun e => hsT (e ▸ h)
          exact Finset.disjoint_left.mp (inv.clean z hz')
            (Finset.mem_erase.mpr ⟨hxs, hm.subset_support h⟩) (Finset.mem_union_right _ hx)
      · have hd : debt' = true := by
          by_contra hne
          simp [qset, hne] at h
        have hx' : x = q := by simpa [qset, hd] using h
        have hd0 : debt = true := (by simpa [hdebt'] using hd : debt = true ∧ q ∉ st.F).1
        exact (inv.owed hd0).2 (hx' ▸ hx)
  · intro z hz hzq
    have hz' := Finset.mem_of_mem_erase hz
    have hzp : z ≠ p := Finset.ne_of_mem_erase hz
    refine st.stay (T := ∅) (by simp) ?_ (by simp) (inv.lower z hz' hzq)
    intro p' hp'
    cases Option.some.inj hp'
    left
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hpq, Ne.symm hzp, fun h => hpH h.2⟩
  · -- rounds
    have h1 : 1 ≤ st.F.card := Finset.card_pos.mpr ⟨p, hpF⟩
    rw [hmode]
    have hb : bonus (Mode.stepC a s q debt' dirty') ≤ 1 := by
      unfold bonus; split <;> simp
    omega
  · -- the potential
    rw [hmode]
    have hC : (run.C.card : ℤ) ≤ (run.C.erase p).card + 1 := by
      have := Finset.pred_card_le_card_erase (s := run.C) (a := p)
      omega
    have hbound : (1 : ℤ) + (if E.Nonempty then 1 else 0) + (if q ∈ st.F then 1 else 0) ≤
        st.F.card := by
      have h1 : 1 ≤ st.F.card := Finset.card_pos.mpr ⟨p, hpF⟩
      split_ifs with hEn hqF hqF
      · obtain ⟨y, hy⟩ := hEn
        obtain ⟨hyF, hyH⟩ := Finset.mem_inter.mp hy
        have hyH' := Finset.mem_of_mem_erase hyH
        have hyp : y ≠ p := fun h => hpH (h ▸ hyH')
        have hyq : y ≠ q := fun h => inv.q_not (h ▸ hyH')
        have := three_le_card hpF hyF hqF (Ne.symm hyp) hpq hyq
        omega
      · obtain ⟨y, hy⟩ := hEn
        obtain ⟨hyF, hyH⟩ := Finset.mem_inter.mp hy
        have hyp : y ≠ p := fun h => hpH (h ▸ Finset.mem_of_mem_erase hyH)
        have := two_le_card hpF hyF (Ne.symm hyp)
        omega
      · have := two_le_card hpF hqF hpq
        omega
      · omega
    have hdi : (if dirty' = true then 1 else 0 : ℤ) ≤
        (if dirty = true then 1 else 0) + (if E.Nonempty then 1 else 0) := by
      cases dirty <;> by_cases hEn : E.Nonempty <;> simp [hdirty', hEn]
    have hde : (if debt = true then 1 else 0 : ℤ) ≤
        (if debt' = true then 1 else 0) + (if q ∈ st.F then 1 else 0) := by
      cases debt <;> by_cases hqF : q ∈ st.F <;> simp [hdebt', hqF]
    simp only [phi]
    linarith

/-- **Step C, the round in which the request at `s` arrives.** -/
theorem stepC1 {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) {a s q : Page} {debt dirty : Bool}
    (hmode : run.mode = .stepC a s q debt dirty) (hsW : s ∉ run.W) :
    ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  classical
  have inv := run.invC hmode
  have hqH := inv.q_not
  have hsH := inv.s_mem
  have hqs : q ≠ s := fun h => hqH (h ▸ hsH)
  obtain ⟨st⟩ := round nonclairvoyant run (if debt then some q else none) fun p' hp' => by
    cases debt
    · simp at hp'
    · cases Option.some.inj (by simpa using hp')
      exact Finset.mem_sdiff.mpr ⟨inv.q_mem, (inv.owed rfl).1⟩
  set E := st.F ∩ run.H with hE
  have hqneedy : debt = true → q ∉ run.needy := fun h => (inv.owed h).2
  have hpf : ∀ p, (if debt then some q else none) = some p → p = q ∧ debt = true := by
    intro p hp
    cases debt
    · simp at hp
    · exact ⟨(Option.some.inj (by simpa using hp)).symm, rfl⟩
  refine st.toRun run.H run.C (fun z => (run.D z).eraseSet E) run.B .normal
    ⟨inv.H_sub, inv.H_card, inv.C_sub, ⟨q, inv.q_C⟩,
      fun z hz => (inv.wf z hz).eraseSet E,
      fun z hz => (Shape.support_eraseSet _ _).trans (Finset.sdiff_subset.trans (inv.supp z hz)),
      ?_, ?_⟩ ?_ ?_
  · intro z hz
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨hxsupp, hxE⟩ := Finset.mem_sdiff.mp (Shape.support_eraseSet _ _ hx)
    have hxH := inv.supp z hz hxsupp
    have hxF : x ∉ st.F := fun h => hxE (Finset.mem_inter.mpr ⟨h, hxH⟩)
    have hxW : x ∉ run.W := by
      by_cases hxs : x = s
      · rw [hxs]; exact hsW
      · exact fun h => Finset.disjoint_left.mp (inv.clean z hz)
          (Finset.mem_erase.mpr ⟨hxs, hxsupp⟩) (Finset.mem_union_left _ h)
    exact st.hole_stays hxW hxF
  · intro z hz T hT
    have hT' : T = ∅ ∨ (run.D z).Mem T := hT.imp_right fun h => (Shape.mem_eraseSet.mp h).1
    have hTH : T ⊆ run.H := by
      rcases hT' with rfl | h
      · exact Finset.empty_subset _
      · exact h.subset_support.trans (inv.supp z hz)
    by_cases hsT : s ∈ T
    · -- the lower schedule, then a pass through `T` ending with `q`
      have hTm : (run.D z).Mem T := hT'.resolve_left fun h => by simp [h] at hsT
      have hzq : z ≠ q := by
        rintro rfl
        have := inv.supp_q (hTm.subset_support hsT)
        simp at this
      obtain ⟨hzV, hzH⟩ := Finset.mem_sdiff.mp (inv.C_sub hz)
      have hzs : z ≠ s := fun h => hzH (h ▸ hsH)
      set X := insert q (insert z (run.H.erase s)) with hX
      set K := S.V \ X with hK
      have hsK : s ∈ K := by
        refine Finset.mem_sdiff.mpr ⟨inv.H_sub hsH, ?_⟩
        simp only [hX, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨Ne.symm hqs, Ne.symm hzs, fun h => h.1 rfl⟩
      have hTK : ∀ x ∈ (T.erase s).toList, x ∉ K := by
        intro x hx hxK
        have hx' := Finset.mem_toList.mp hx
        refine (Finset.mem_sdiff.mp hxK).2 ?_
        simp only [hX, Finset.mem_insert]
        exact Or.inr (Or.inr (Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase hx', hTH (Finset.mem_of_mem_erase hx')⟩))
      have hqK : q ∉ K := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      have hqT : q ∉ T := fun h => hqH (hTH h)
      have hnodup : ((T.erase s).toList ++ [q]).Nodup :=
        List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton q, by
          intro x hx y hy
          rw [List.mem_singleton.mp hy]
          exact fun h => hqT (h ▸ Finset.mem_of_mem_erase (Finset.mem_toList.mp hx))⟩
      obtain ⟨hvalid, hcache⟩ := cacheAfter_chain st.t hsK hTK hqK hnodup
      have hcover : ∀ x, (x ∉ insert z run.H ∨ x ∈ T) →
          x ∉ X ∨ x ∈ (∅ : Finset Page) ∨ x ∈ (T.erase s).toList ++ [q] := by
        intro x hx
        by_cases hxq : x = q
        · exact Or.inr (Or.inr (by simp [hxq]))
        rcases hx with hx | hx
        · left
          simp only [hX, Finset.mem_insert, Finset.mem_erase, not_or] at hx ⊢
          exact ⟨hxq, hx.1, fun h => hx.2 h.2⟩
        · by_cases hxs : x = s
          · left
            rw [hxs]
            exact (Finset.mem_sdiff.mp hsK).2
          · exact Or.inr (Or.inr (List.mem_append_left _
              (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxs, hx⟩))))
      have w := st.transport X ∅ (insert z run.H) T ((T.erase s).toList ++ [q]) run.B s
        (fun x _ hx => hcover x hx)
        (fun p hp => Or.inr (Or.inr (by rw [(hpf p hp).1]; simp)))
        (fun x _ hx => (hcover x hx).imp_right
          fun h => h.resolve_left (Finset.notMem_empty x)) hvalid
        (inv.lower z hz hzq)
      rw [hcache] at w
      have hcacheEq : insert q (K.erase s) = S.V \ insert z run.H := by
        ext x
        simp only [hK, hX, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, not_or]
        constructor
        · rintro (rfl | ⟨hxs, hxV, hxq, hxz, hxH⟩)
          · exact ⟨inv.q_mem, fun h => hzq h.symm, hqH⟩
          · exact ⟨hxV, hxz, fun h => hxH ⟨hxs, h⟩⟩
        · rintro ⟨hxV, hxz, hxH⟩
          by_cases hxq : x = q
          · exact Or.inl hxq
          · exact Or.inr ⟨fun h => hxH (h ▸ hsH), hxV, hxq, hxz, fun h => hxH h.2⟩
      rw [hcacheEq] at w
      refine w.mono (fun _ h => h) ?_
      simp only [List.length_append, Finset.length_toList, List.length_singleton,
        Finset.card_erase_of_mem hsT]
      have : 1 ≤ T.card := Finset.card_pos.mpr ⟨s, hsT⟩
      omega
    · -- the upper schedule
      have w := inv.upper z hz T (hT'.imp_right fun h => ⟨h, hsT⟩)
      refine st.stay ?_ ?_ ?_ w
      · exact fun x hx => Or.inl (Finset.mem_union_left _ hx)
      · intro p hp
        obtain ⟨rfl, hd⟩ := hpf p hp
        right
        refine ⟨Finset.mem_union_right _ ?_, hqneedy hd⟩
        simp [qset, hd]
      · intro x hx hxT
        exfalso
        rcases hT' with rfl | hm
        · simp at hxT
        · have hxs : x ≠ s := fun e => hsT (e ▸ hxT)
          exact Finset.disjoint_left.mp (inv.clean z hz)
            (Finset.mem_erase.mpr ⟨hxs, hm.subset_support hxT⟩) (Finset.mem_union_right _ hx)
  · -- rounds
    rw [hmode]
    cases debt
    · simp [bonus]
    · have hqF : q ∈ st.F := st.forced q (by simp)
      have := Finset.card_pos.mpr ⟨q, hqF⟩
      simp [bonus]
      omega
  · -- the potential
    rw [hmode]
    have hΓ : Gamma run.H run.C st.W (fun z => (run.D z).eraseSet E) →
        dirty = true ∨ E.Nonempty := by
      intro hG
      by_contra hne
      push_neg at hne
      have hd : dirty = false := by simpa using hne.1
      have hE0 : E = ∅ := hne.2
      obtain ⟨t1, t2, t3, t4⟩ := inv.tidy hd
      refine not_gamma_of_card (D := fun z => (run.D z).eraseSet E) ?_ ?_ hG
      · rw [Finset.disjoint_left]
        intro x hx hxW
        have hxF : x ∉ st.F := fun h => by
          have : x ∈ E := Finset.mem_inter.mpr ⟨h, hx⟩
          rw [hE0] at this
          exact Finset.notMem_empty x this
        have hxW' : x ∉ run.W := by
          by_cases hxs : x = s
          · rw [hxs]; exact hsW
          · exact Finset.disjoint_left.mp t4 (Finset.mem_erase.mpr ⟨hxs, hx⟩)
        exact st.hole_stays hxW' hxF (Finset.mem_union_left _ hxW)
      · intro z hz
        simp only [hE0, Shape.eraseSet_empty]
        have h3 : run.H.card = 3 := inv.H_card
        by_cases hzq : z = q
        · rw [hzq, t2]
          simp only [Shape.support]
          rw [Finset.card_erase_of_mem hsH]
          omega
        · by_cases hza : z = a
          · rw [hza, t3 (hza ▸ hz)]
            simp only [Shape.support]
            omega
          · rw [t1 z hz hzq hza]
            simp only [Shape.support]
            omega
    have hF : debt = true → (1 : ℤ) ≤ st.F.card := fun h => by
      exact_mod_cast Finset.card_pos.mpr ⟨q, st.forced q (by simp [h])⟩
    have hEF : E.Nonempty → (1 : ℤ) ≤ st.F.card ∧ (debt = true → (2 : ℤ) ≤ st.F.card) := by
      intro ⟨y, hy⟩
      obtain ⟨hyF, hyH⟩ := Finset.mem_inter.mp hy
      refine ⟨by exact_mod_cast Finset.card_pos.mpr ⟨y, hyF⟩, fun h => ?_⟩
      have hqF := st.forced q (by simp [h])
      exact_mod_cast two_le_card hyF hqF fun e => hqH (e ▸ hyH)
    have h0 : (0 : ℤ) ≤ st.F.card := by positivity
    have hkey : (if Gamma run.H run.C st.W (fun z => (run.D z).eraseSet E) then 1 else 0 : ℤ) +
        (if debt = true then 1 else 0) ≤ (if dirty = true then 1 else 0) + st.F.card := by
      by_cases hG : Gamma run.H run.C st.W (fun z => (run.D z).eraseSet E)
      · rw [if_pos hG]
        rcases hΓ hG with hd | hEn
        · rw [if_pos hd]
          by_cases hdb : debt = true
          · rw [if_pos hdb]; linarith [hF hdb]
          · rw [if_neg hdb]; linarith
        · obtain ⟨h1, h2⟩ := hEF hEn
          by_cases hdb : debt = true
          · rw [if_pos hdb]; have := h2 hdb; split_ifs <;> linarith
          · rw [if_neg hdb]; split_ifs <;> linarith
      · rw [if_neg hG]
        by_cases hdb : debt = true
        · rw [if_pos hdb]; have := hF hdb; split_ifs <;> linarith
        · rw [if_neg hdb]; split_ifs <;> linarith
    simp only [phi]
    linarith

end
end PagingWithDelay.NonclairvoyantLowerBound
