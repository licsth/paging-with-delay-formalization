import Proofs.NonclairvoyantLowerBound.StepA
import Proofs.NonclairvoyantLowerBound.StepB
import Proofs.NonclairvoyantLowerBound.StepC0
import Proofs.NonclairvoyantLowerBound.StepC

/-!
# The adversary's choice of step

Step A while the algorithm holds a page of `H` or Step C does not apply, Step B
with one candidate left, Step C otherwise; inside Step C, (C2) while `s` is
cached. Every state has a successor.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- **Every state has a successor.** -/
theorem advance {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) : ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  classical
  cases hmode : run.mode with
  | stepC a s q debt dirty =>
      by_cases hsW : s ∈ run.W
      · exact stepC2 nonclairvoyant run hmode hsW
      · exact stepC1 nonclairvoyant run hmode hsW
  | normal =>
      have inv := run.invN hmode
      have hholes := run.card_holes
      -- the holes outside `H`
      set O := (S.V \ run.W) \ run.H with hO
      have hOcard : (S.V \ run.W).card = O.card + ((S.V \ run.W) ∩ run.H).card :=
        (Finset.card_sdiff_add_card_inter _ _).symm
      have hinter : ((S.V \ run.W) ∩ run.H).card ≤ 3 :=
        inv.H_card ▸ Finset.card_le_card Finset.inter_subset_right
      by_cases hHW : (run.H ∩ run.W).Nonempty
      · -- Step A at a hole outside `H` that leaves a candidate
        obtain ⟨y, hy⟩ := hHW
        have hinter' : ((S.V \ run.W) ∩ run.H).card ≤ 2 := by
          have hsub : (S.V \ run.W) ∩ run.H ⊆ run.H.erase y := by
            intro x hx
            obtain ⟨hxV, hxH⟩ := Finset.mem_inter.mp hx
            refine Finset.mem_erase.mpr ⟨?_, hxH⟩
            rintro rfl
            exact (Finset.mem_sdiff.mp hxV).2 (Finset.mem_inter.mp hy).2
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hy).1, inv.H_card] at this
          exact this
        obtain ⟨c, hc⟩ := inv.C_ne
        have hpos : 1 ≤ (O.erase c).card := by
          have := Finset.pred_card_le_card_erase (s := O) (a := c)
          omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
        obtain ⟨hpc, hpO⟩ := Finset.mem_erase.mp hp
        obtain ⟨hpV, hpH⟩ := Finset.mem_sdiff.mp hpO
        refine stepA nonclairvoyant run hmode hpV hpH ⟨c, Finset.mem_erase.mpr ⟨Ne.symm hpc, hc⟩⟩ ?_
        rintro ⟨-, -, -, -, -, -, h⟩
        rw [h] at hy
        exact Finset.notMem_empty y hy
      · have hHW0 : run.H ∩ run.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHW
        -- `H` consists of holes, so exactly one hole `q` lies outside `H`
        have hHholes : run.H ⊆ S.V \ run.W := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨inv.H_sub hx, fun hxW => ?_⟩
          have : x ∈ run.H ∩ run.W := Finset.mem_inter.mpr ⟨hx, hxW⟩
          rw [hHW0] at this
          exact Finset.notMem_empty x this
        have hinter3 : (S.V \ run.W) ∩ run.H = run.H := Finset.inter_eq_right.mpr hHholes
        rw [hinter3, inv.H_card, hholes] at hOcard
        obtain ⟨q, hOq⟩ := Finset.card_eq_one.mp (by omega : O.card = 1)
        have hqO : q ∈ O := by rw [hOq]; exact Finset.mem_singleton_self q
        obtain ⟨hq, hqH⟩ := Finset.mem_sdiff.mp hqO
        have hunique : ∀ x ∈ S.V \ run.W, x ∉ run.H → x = q := fun x hx hxH =>
          Finset.mem_singleton.mp (hOq ▸ Finset.mem_sdiff.mpr ⟨hx, hxH⟩)
        by_cases hCq : run.C = {q}
        · -- Step B
          by_cases hempty : (run.D q).IsEmpty
          · obtain ⟨a, ha⟩ : run.H.Nonempty := Finset.card_pos.mp (by rw [inv.H_card]; omega)
            exact stepB nonclairvoyant run hmode hHW0 hq hqH hCq ha (Or.inr hempty)
          · have hqC : q ∈ run.C := by rw [hCq]; exact Finset.mem_singleton_self q
            obtain ⟨a, ha⟩ : ∃ a, (run.D q).Mem {a} := by
              by_contra h
              push_neg at h
              exact hempty (Shape.isEmpty_of_forall (inv.wf q hqC) h)
            have haH : a ∈ run.H :=
              inv.supp q hqC (ha.subset_support (Finset.mem_singleton_self a))
            exact stepB nonclairvoyant run hmode hHW0 hq hqH hCq haH (Or.inl ha)
        · by_cases hcase : ∃ s x, run.C = {q, s} ∧ q ≠ s ∧ (run.D s).IsSingle x ∧
              (run.D q).Mem {x}
          · -- Step C
            obtain ⟨s, a, hC, hqs, hsing, hqa⟩ := hcase
            exact stepC0 nonclairvoyant run hmode hHW0 hq hqH hunique hC hqs hsing hqa
          · -- Step A at `q`
            have hne : (run.C.erase q).Nonempty := by
              obtain ⟨c, hc⟩ := inv.C_ne
              by_cases hcq : c = q
              · by_contra h
                apply hCq
                rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
                rcases h with h | h
                · rw [h] at hc; exact absurd hc (Finset.notMem_empty c)
                · exact h
              · exact ⟨c, Finset.mem_erase.mpr ⟨hcq, hc⟩⟩
            refine stepA nonclairvoyant run hmode hq hqH hne ?_
            rintro ⟨s, x, h1, h2, h3, h4, -⟩
            exact hcase ⟨s, x, h1, h2, h3, h4⟩

/-- **The construction runs for any number of rounds.** -/
theorem exists_run_rounds {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (start : Run alg S) (n : ℕ) :
    ∃ run : Run alg S, start.rounds + n ≤ run.rounds := by
  induction n with
  | zero => exact ⟨start, le_rfl⟩
  | succ n ih =>
      obtain ⟨run, hrun⟩ := ih
      obtain ⟨next, hnext⟩ := advance nonclairvoyant run
      exact ⟨next, by omega⟩

end
end PagingWithDelay.NonclairvoyantLowerBound
