import Proofs.NonclairvoyantLowerBound.Init
import Proofs.Basic.PageUniverse
import Proofs.Basic.Competitive
import Mathlib.Tactic.Linarith

/-!
# The `k + 1` lower bound against nonclairvoyant deadline algorithms

After `2N` rounds the algorithm has paid at least `N` (`Run.rounds_le`). A
candidate's schedule plus one pass through its four holes at the clock serves
every request and costs at most `B + 4` (`Run.exists_comparator`), and
`(k+1)·B ≤ ALG + (k+1)² + 5` (`Run.budget_le`). So `(k+1)·OPT ≤ ALG + c_k`, and
no ratio below `k + 1` survives.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- Some candidate's schedule, with four holes and nothing served in advance. -/
theorem Run.exists_base {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S) :
    ∃ X : Finset Page, X ⊆ S.V ∧ X.card = 4 ∧ WitN S run.specs run.clock X ∅ run.B := by
  have hcard : ∀ {z : Page} {H : Finset Page}, z ∈ S.V \ H → H ⊆ S.V → H.card = 3 →
      insert z H ⊆ S.V ∧ (insert z H).card = 4 := fun hz hH h3 => by
    obtain ⟨hzV, hzH⟩ := Finset.mem_sdiff.mp hz
    exact ⟨Finset.insert_subset hzV hH, by rw [Finset.card_insert_of_notMem hzH, h3]⟩
  cases hmode : run.mode with
  | normal =>
      have inv := run.invN hmode
      obtain ⟨z, hz⟩ := inv.C_ne
      obtain ⟨h1, h2⟩ := hcard (inv.C_sub hz) inv.H_sub inv.H_card
      exact ⟨_, h1, h2, by simpa using inv.wit z hz ∅ (Or.inl rfl)⟩
  | stepC a s q debt dirty =>
      have inv := run.invC hmode
      obtain ⟨h1, h2⟩ := hcard (inv.C_sub inv.q_C) inv.H_sub inv.H_card
      refine ⟨_, h1, h2, ?_⟩
      have w := inv.upper q inv.q_C ∅ (Or.inl rfl)
      refine (w.mono (fun r hr => ⟨hr.1, ?_⟩) (by simp))
      rcases hr.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · simp at h

/-- **The comparator**, meeting every deadline at cost at most `B + 4`. -/
theorem Run.exists_comparator {alg : DeadlineAlgorithm Page} {S : Setup Page}
    (run : Run alg S) :
    ∃ comparator : Schedule Page, comparator.Feasible (instanceOf S run.specs run.chrono) ∧
      (∀ request ∈ (instanceOf S run.specs run.chrono).requests,
        comparator.requestCost request = 0) ∧
      comparator.totalCost (instanceOf S run.specs run.chrono) ≤ ((run.B + 4 : ℕ) : Cost) := by
  classical
  obtain ⟨X, hXV, hXcard, w⟩ := run.exists_base
  set K := S.V \ X with hK
  have hKcard : K.card = S.k := by
    rw [hK, Finset.card_sdiff_of_subset hXV, S.hV, hXcard]
    omega
  obtain ⟨y, hy⟩ : K.Nonempty := Finset.card_pos.mp (by rw [hKcard]; exact S.hk)
  have hyX : y ∉ X := (Finset.mem_sdiff.mp hy).2
  obtain ⟨hvalid, -⟩ := chain_spec run.clock (K.erase y) X.toList y
    (Finset.notMem_erase y K)
    (fun p hp h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_toList.mp hp))
    (List.nodup_cons.mpr ⟨fun h => hyX (Finset.mem_toList.mp h), Finset.nodup_toList X⟩)
  rw [Finset.insert_erase hy] at hvalid
  have w' := w.advance (O' := fun r => r ∈ run.specs) le_rfl y X.toList hvalid fun r hr => by
    refine ⟨run.arrival_le r hr, ?_⟩
    by_cases hcase : r.page ∈ X ∧ r.deadline = 1
    · exact Or.inl ⟨Finset.mem_toList.mpr hcase.1, hcase.2 ▸ run.clock_lt.le⟩
    · refine Or.inr (Or.inr ⟨r, ⟨hr, ?_⟩, rfl, rfl, Or.inl le_rfl⟩)
      by_cases hX : r.page ∈ X
      · left
        rcases run.deadline_cases r hr with h | ⟨-, h⟩
        · exact absurd ⟨hX, h⟩ hcase
        · exact h.trans_lt run.clock_lt
      · exact Or.inr (Or.inl hX)
  obtain ⟨moves, hmv, hchrono, -, hlen, -, hserves⟩ := w'
  obtain ⟨comparator, hfeas, hcost, hmeets⟩ :=
    exists_schedule_of_moves S (chrono := run.chrono) hmv hchrono fun r hr => hserves r hr
  refine ⟨comparator, hfeas, hmeets, hcost.trans ?_⟩
  rw [Finset.length_toList, hXcard] at hlen
  exact_mod_cast hlen

/-- The algorithm pays at least once per event of its trace up to the clock. -/
theorem Run.past_le_cost {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S) :
    (run.past.length : Cost) ≤
      (alg (instanceOf S run.specs run.chrono)).totalCost (instanceOf S run.specs run.chrono) := by
  rw [← run.past_eq]
  calc ((List.filter _ (alg (instanceOf S run.specs run.chrono)).events).length : Cost)
      ≤ ((alg (instanceOf S run.specs run.chrono)).events.length : Cost) := by
        exact_mod_cast List.length_filter_le _ _
    _ ≤ _ := by
        unfold Schedule.totalCost Schedule.fetchCount
        exact le_self_add

/-- The budget is paid for by the algorithm: `(k+1)·B ≤ |trace| + (k+1)² + 5`. -/
theorem Run.budget_le {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S) :
    (S.k + 1) * run.B ≤ run.past.length + ((S.k + 1) * (S.k + 1) + 5) := by
  have hpot := run.potential
  have hCcard : ∀ {H C : Finset Page}, C ⊆ S.V \ H → (C.card : ℤ) ≤ S.k + 4 := fun h => by
    have := Finset.card_le_card (h.trans Finset.sdiff_subset)
    rw [S.hV] at this
    exact_mod_cast this
  have hphi : (-4 : ℤ) ≤ phi S.k run.H run.C run.W run.D run.mode := by
    cases hmode : run.mode with
    | normal =>
        have := hCcard (run.invN hmode).C_sub
        simp only [phi]
        split_ifs <;> omega
    | stepC a s q debt dirty =>
        have := hCcard (run.invC hmode).C_sub
        simp only [phi]
        split_ifs <;> omega
  have : ((S.k + 1) * run.B : ℤ) ≤ run.past.length + ((S.k + 1) * (S.k + 1) + 5) := by
    push_cast at hpot ⊢
    linarith
  exact_mod_cast this


/-- `V` is the image of `pages`, the initial cache its first `k` pages. -/
def setupOf {k : ℕ} (hk : 1 ≤ k) (pages : Fin (k + 4) ↪ Page) : Setup Page where
  k := k
  hk := hk
  V := Finset.univ.map pages
  hV := by simp
  init := (List.finRange k).map fun i => pages (Fin.castLE (by omega) i)
  init_nodup := (List.nodup_finRange k).map fun i j h =>
    Fin.castLE_injective _ (pages.injective h)
  init_length := by simp
  init_sub := fun page h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    simp

/-- **Quantitative form**: `ALG ≥ N` and `(k+1)·OPT ≤ ALG + (k+1)² + 4(k+1) + 5`. -/
theorem exists_input_quantitative {alg : DeadlineAlgorithm Page}
    (nonclairvoyant : alg.Nonclairvoyant) {k : ℕ} (hk : 1 ≤ k) (pages : Fin (k + 4) ↪ Page)
    (N : ℕ) :
    ∃ (input : Instance Page) (comparator : Schedule Page),
      input.cacheSize = k ∧
      input.pageUniverse.card ≤ k + 4 ∧
      comparator.Feasible input ∧
      (∀ request ∈ input.requests, comparator.requestCost request = 0) ∧
      (N : Cost) ≤ (alg input).totalCost input ∧
      (k + 1 : Cost) * comparator.totalCost input ≤
        (alg input).totalCost input + (((k + 1) * (k + 1) + 4 * (k + 1) + 5 : ℕ) : Cost) := by
  set S := setupOf hk pages
  obtain ⟨start, hstart⟩ := exists_initial alg S
  obtain ⟨run, hrun⟩ := exists_run_rounds nonclairvoyant start (2 * N)
  obtain ⟨comparator, hfeas, hmeets, hcost⟩ := run.exists_comparator
  have halg := run.past_le_cost
  have hN : N ≤ run.past.length := by
    have := run.rounds_le
    omega
  have hB := run.budget_le
  refine ⟨instanceOf S run.specs run.chrono, comparator, rfl, ?_, hfeas, hmeets,
    le_trans (by exact_mod_cast hN) halg, ?_⟩
  · refine (Instance.card_pageUniverse_le (pages := S.V) S.init_sub ?_).trans_eq S.hV
    intro request hreq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hreq
    exact run.page_mem r hr
  · have hnat : (k + 1) * (run.B + 4) ≤
        run.past.length + ((k + 1) * (k + 1) + 4 * (k + 1) + 5) := by
      have hB' : (k + 1) * run.B ≤ run.past.length + ((k + 1) * (k + 1) + 5) := hB
      rw [Nat.mul_add]
      omega
    calc (k + 1 : Cost) * comparator.totalCost (instanceOf S run.specs run.chrono)
        ≤ (k + 1 : Cost) * ((run.B + 4 : ℕ) : Cost) := by gcongr
      _ ≤ (run.past.length : Cost) + (((k + 1) * (k + 1) + 4 * (k + 1) + 5 : ℕ) : Cost) := by
          exact_mod_cast hnat
      _ ≤ _ := by gcongr

/-- **The arithmetic endgame**: no ratio below `k + 1` survives for large `N`. -/
theorem no_ratio_below_k_add_one (k c : ℕ) (r β : Cost) (hr : r < k + 1) :
    ∃ N : ℕ, ∀ alg opt : Cost, (N : Cost) ≤ alg → (k + 1 : Cost) * opt ≤ alg + c →
      r * opt + β < alg := by
  have hrreal : (r : ℝ) < k + 1 := by exact_mod_cast hr
  have hpos : (0 : ℝ) < k + 1 - r := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((r : ℝ) * c + (k + 1) * β) / (k + 1 - r))
  rw [div_lt_iff₀ hpos] at hN
  refine ⟨N, fun alg opt halg hopt => ?_⟩
  have hoptreal : (k + 1 : ℝ) * opt ≤ alg + c := by exact_mod_cast hopt
  have halgreal : (N : ℝ) ≤ alg := by exact_mod_cast halg
  have h1 : (r : ℝ) * ((k + 1) * opt) ≤ r * (alg + c) :=
    mul_le_mul_of_nonneg_left hoptreal r.coe_nonneg
  have h2 : (N : ℝ) * (k + 1 - r) ≤ alg * (k + 1 - r) :=
    mul_le_mul_of_nonneg_right halgreal hpos.le
  have hkey : (k + 1 : ℝ) * (r * opt + β) < (k + 1) * alg := by
    nlinarith
  exact_mod_cast lt_of_mul_lt_mul_left hkey (by positivity)

/-- **The `k + 1` lower bound** on inputs using at most `k + 4` pages. -/
theorem not_competitive_pageUniverse {k : ℕ} (hk : 1 ≤ k) (pages : Fin (k + 4) ↪ Page)
    {algorithm : DeadlineAlgorithm Page} (nonclairvoyant : algorithm.Nonclairvoyant)
    {ratio : ℕ → Cost} (hratio : ratio k < k + 1) :
    ¬ algorithm.Competitive ratio fun input => input.pageUniverse.card ≤ input.cacheSize + 4 :=
  DeadlineAlgorithm.not_competitive_of_schedules fun additive => by
    obtain ⟨N, hN⟩ := no_ratio_below_k_add_one k ((k + 1) * (k + 1) + 4 * (k + 1) + 5)
      (ratio k) (additive k) hratio
    obtain ⟨input, comparator, hsize, hcard, hfeas, hmeets, halg, hcost⟩ :=
      exists_input_quantitative nonclairvoyant hk pages N
    subst hsize
    exact ⟨input, comparator, hcard, hfeas, hmeets, hN _ _ halg hcost⟩

/-- **The `k + 1` lower bound** without restricting the inputs. -/
theorem not_competitive {k : ℕ} (hk : 1 ≤ k) (pages : Fin (k + 4) ↪ Page)
    {algorithm : DeadlineAlgorithm Page} (nonclairvoyant : algorithm.Nonclairvoyant)
    {ratio : ℕ → Cost} (hratio : ratio k < k + 1) :
    ¬ algorithm.Competitive ratio := fun ⟨additive, h⟩ =>
  not_competitive_pageUniverse hk pages nonclairvoyant hratio
    ⟨additive, fun comparator input _ => h comparator input trivial⟩

end
end PagingWithDelay.NonclairvoyantLowerBound
