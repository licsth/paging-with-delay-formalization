import Proofs.NonclairvoyantLowerBound.Run

/-!
# The steps of the adversary

Each step is one round with new bookkeeping, satisfying the amortized
inequality `(k+1)·ΔB + ΔΦ ≤ |F|` of Lemma `lem:amort`. Inside Step C the
potential is `(k+1-|𝒞|) + [dirty] - [debt]`, so that the inequality holds for
each round, not only for Step C as a whole.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-! ## Common facts -/

theorem Run.invN {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S)
    (h : run.mode = .normal) :
    InvN S run.specs run.clock run.W run.needy run.H run.C run.D run.B := by
  have := run.inv
  rw [h] at this
  exact this

theorem Run.invC {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S)
    {a s q : Page} {debt dirty : Bool} (h : run.mode = .stepC a s q debt dirty) :
    InvC S run.specs run.clock run.W run.needy run.H run.C run.D run.B a s q debt dirty := by
  have := run.inv
  rw [h] at this
  exact this

theorem Run.card_holes {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S) :
    (S.V \ run.W).card = 4 := by
  obtain ⟨-, hsub, hcard⟩ := run.vgood
  rw [Finset.card_sdiff_of_subset hsub, S.hV, hcard]
  omega

theorem Run.W_nonempty {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S) :
    run.W.Nonempty := by
  rw [← Finset.card_pos, run.vgood.2.2]
  exact S.hk

/-- The pages that become needy after a round. -/
abbrev Step.needy {alg : DeadlineAlgorithm Page} {S : Setup Page} {run : Run alg S}
    {pf : Option Page} (st : Step run pf) : Finset Page :=
  (S.V \ st.W) ∩ (run.W ∪ st.F)

/-- A hole the algorithm did not fetch in the round stays a hole and is not needy. -/
theorem Step.hole_stays {alg : DeadlineAlgorithm Page} {S : Setup Page} {run : Run alg S}
    {pf : Option Page} (st : Step run pf) {x : Page} (hW : x ∉ run.W) (hF : x ∉ st.F) :
    x ∉ st.W ∪ st.needy := by
  intro hx
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp (st.W_sub hx) with h | h
    · exact hW h
    · exact hF h
  · rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with h | h
    · exact hW h
    · exact hF h

/-- **Assembling the next state.** -/
theorem Step.toRun {alg : DeadlineAlgorithm Page} {S : Setup Page} {run : Run alg S}
    {pf : Option Page} (st : Step run pf) (H C : Finset Page) (D : Page → Shape Page)
    (B : ℕ) (mode : Mode Page)
    (hinv : Inv S st.specs st.t st.W st.needy H C D B mode)
    (hrounds : 1 + bonus mode ≤ bonus run.mode + 2 * st.F.card)
    (hpot : (S.k + 1 : ℤ) * B + phi S.k H C st.W D mode ≤
      (S.k + 1 : ℤ) * run.B + phi S.k run.H run.C run.W run.D run.mode + st.F.card) :
    ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  have h1 := run.rounds_le
  have h2 := run.potential
  have h3 := st.F_card
  refine ⟨{
    specs := st.specs
    chrono := st.chrono
    clock := st.t
    clock_lt := st.t_lt
    arrival_le := st.arrival_le
    deadline_cases := st.deadline_cases
    page_mem := st.page_mem
    past := st.past
    past_eq := st.past_eq
    W := st.W
    needy := st.needy
    vgood := st.vgood
    needy_sub := Finset.inter_subset_left
    pending := st.pending
    H := H
    C := C
    D := D
    B := B
    mode := mode
    inv := hinv
    rounds := run.rounds + 1
    rounds_le := by omega
    potential := by
      have : (run.past.length : ℤ) + st.F.card ≤ st.past.length := by exact_mod_cast h3
      push_cast at h2 ⊢
      linarith }, rfl⟩

/-- A round forcing the page `pf`, if it is a hole. -/
theorem round {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) (pf : Option Page)
    (hpf : ∀ p, pf = some p → p ∈ S.V \ run.W) : Nonempty (Step run pf) := by
  classical
  by_cases h : ∃ p, pf = some p ∧ p ∉ run.needy
  · obtain ⟨p, hp, hneedy⟩ := h
    obtain ⟨r, hr, hpage, hdl, hmiss, hearly⟩ := run.pending p (hpf p hp) hneedy
    refine round_core nonclairvoyant run pf (some r) ?_ ?_
    · intro r' hr'
      cases Option.some.inj hr'
      exact ⟨hr, hpage ▸ hp, hpage ▸ hneedy, hdl, hpage ▸ hmiss, hpage ▸ hearly⟩
    · intro p' hp'
      rw [hp] at hp'
      cases Option.some.inj hp'
      exact ⟨hpf p hp, Or.inr ⟨r, rfl, hpage⟩⟩
  · push_neg at h
    refine round_core nonclairvoyant run pf none (by simp) ?_
    intro p hp
    exact ⟨hpf p hp, Or.inl (h p hp)⟩

/-- Transport without moving. -/
theorem Step.stay {alg : DeadlineAlgorithm Page} {S : Setup Page} {run : Run alg S}
    {pf : Option Page} (st : Step run pf) {X T T' : Finset Page} {c : ℕ}
    (hT : ∀ x ∈ T', x ∈ T ∨ x ∉ X)
    (h2 : ∀ p, pf = some p → p ∉ X ∨ (p ∈ T ∧ p ∉ run.needy))
    (h3 : ∀ x ∈ run.needy, x ∈ T' → x ∉ X)
    (w : WitN S run.specs run.clock X T c) : WitN S st.specs st.t X T' c := by
  obtain ⟨z, -⟩ : S.V.Nonempty := Finset.card_pos.mp (by rw [S.hV]; omega)
  have := st.transport X T X T' [] c z ?_ ?_ ?_ trivial w
  · simpa [chain, WitN] using this
  · intro x _ hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · rcases hT x hx with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  · intro p hp
    rcases h2 p hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro x hx hcase
    rcases hcase with h | h
    · exact Or.inl h
    · exact Or.inl (h3 x hx h)

/-- At least three distinct fetched pages. -/
theorem three_le_card {F : Finset Page} {x y z : Page} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ F.card := by
  have hsub : ({x, y, z} : Finset Page) ⊆ F := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
  exact this

omit [DecidableEq Page] in
theorem two_le_card {F : Finset Page} {x y : Page} (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) :
    2 ≤ F.card :=
  Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩

end
end PagingWithDelay.NonclairvoyantLowerBound
