import Proofs.NonclairvoyantLowerBound.Steps

/-!
# Step A: forcing a hole outside `H`

The forced page leaves `𝒞`. `γ` does not rise, because the one case in which it
would is handled by Step C.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- **Step A.** -/
theorem stepA {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) (hmode : run.mode = .normal)
    {p : Page} (hp : p ∈ S.V \ run.W) (hpH : p ∉ run.H) (hne : (run.C.erase p).Nonempty)
    (hnot : ¬ ∃ s x, run.C = {p, s} ∧ p ≠ s ∧ (run.D s).IsSingle x ∧ (run.D p).Mem {x} ∧
      run.H ∩ run.W = ∅) :
    ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  classical
  have inv := run.invN hmode
  obtain ⟨st⟩ := round nonclairvoyant run (some p) fun p' hp' => by
    cases Option.some.inj hp'
    exact hp
  have hpF : p ∈ st.F := st.forced p rfl
  set E := st.F ∩ run.H with hE
  refine st.toRun run.H (run.C.erase p) (fun z => (run.D z).eraseSet E) run.B .normal
    ⟨inv.H_sub, inv.H_card, (Finset.erase_subset _ _).trans inv.C_sub, hne, ?_, ?_, ?_, ?_⟩
    ?_ ?_
  · intro z hz
    exact (inv.wf z (Finset.mem_of_mem_erase hz)).eraseSet E
  · intro z hz
    exact (Shape.support_eraseSet _ _).trans
      (Finset.sdiff_subset.trans (inv.supp z (Finset.mem_of_mem_erase hz)))
  · intro z hz
    have hz' := Finset.mem_of_mem_erase hz
    rw [Finset.disjoint_left]
    intro x hx
    have hx' := Finset.mem_sdiff.mp (Shape.support_eraseSet _ _ hx)
    have hxH := inv.supp z hz' hx'.1
    have hxF : x ∉ st.F := fun h => hx'.2 (Finset.mem_inter.mpr ⟨h, hxH⟩)
    have hxW : x ∉ run.W := fun h =>
      Finset.disjoint_left.mp (inv.clean z hz') hx'.1 (Finset.mem_union_left _ h)
    exact st.hole_stays hxW hxF
  · intro z hz T hT
    have hz' := Finset.mem_of_mem_erase hz
    have hzp : z ≠ p := Finset.ne_of_mem_erase hz
    have hT' : T = ∅ ∨ (run.D z).Mem T := hT.imp_right fun h => (Shape.mem_eraseSet.mp h).1
    refine st.stay (fun x hx => Or.inl hx) ?_ ?_ (inv.wit z hz' T hT')
    · intro p' hp'
      cases Option.some.inj hp'
      left
      simp [Ne.symm hzp, hpH]
    · intro x hx hxT
      exfalso
      rcases hT' with rfl | hT'
      · simp at hxT
      · exact Finset.disjoint_left.mp (inv.clean z hz') (hT'.subset_support hxT)
          (Finset.mem_union_right _ hx)
  · have := Finset.card_pos.mpr ⟨p, hpF⟩
    simp only [bonus, hmode]
    omega
  · have hcard : (run.C.card : ℤ) ≤ (run.C.erase p).card + 1 := by
      have := Finset.pred_card_le_card_erase (s := run.C) (a := p)
      omega
    have hF1 : (1 : ℤ) ≤ st.F.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hpF⟩
    simp only [phi, hmode]
    by_cases hEe : E = ∅
    · have hD : (fun z => (run.D z).eraseSet E) = run.D := by
        funext z
        rw [hEe, Shape.eraseSet_empty]
      rw [hD]
      have hΓ : Gamma run.H (run.C.erase p) st.W run.D → Gamma run.H run.C run.W run.D := by
        intro h
        have h' := h.mono_W (W := run.W) (by
          intro x hx
          rw [Finset.mem_inter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          rcases Finset.mem_union.mp (st.W_sub hx.2) with h | h
          · exact h
          · have hxE : x ∈ E := Finset.mem_inter.mpr ⟨h, hx.1⟩
            rw [hEe] at hxE
            exact absurd hxE (Finset.notMem_empty x))
        rcases Gamma.of_erase h' with h | h
        · exact h
        · exact absurd h hnot
      split_ifs with h1 h2 <;> first | omega | exact absurd (hΓ h1) h2
    · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hEe
      obtain ⟨hyF, hyH⟩ := Finset.mem_inter.mp hy
      have hF2 : (2 : ℤ) ≤ st.F.card := by
        have : 1 < st.F.card := Finset.one_lt_card.mpr
          ⟨p, hpF, y, hyF, fun h => hpH (h ▸ hyH)⟩
        omega
      split_ifs <;> omega

end
end PagingWithDelay.NonclairvoyantLowerBound
