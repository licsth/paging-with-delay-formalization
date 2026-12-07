import Proofs.NonclairvoyantLowerBound.Advance

/-!
# The initial state

No requests, clock `0`. `H` is three of the four holes, every other page of `V`
is a candidate with no promises, and `B = k`: a candidate's schedule reaches its
cache at time `0` with at most `k` fetches.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- **The initial state.** -/
theorem exists_initial (alg : DeadlineAlgorithm Page) (S : Setup Page) :
    ∃ run : Run alg S, run.rounds = 0 := by
  classical
  set C0 := S.init.toFinset with hC0
  have hC0card : C0.card = S.k := by
    rw [hC0, List.toFinset_card_of_nodup S.init_nodup, S.init_length]
  have hC0V : C0 ⊆ S.V := fun x hx => S.init_sub x (List.mem_toFinset.mp hx)
  have chrono : ([] : List (Spec Page)).Pairwise fun first second =>
      first.arrival ≤ second.arrival := List.Pairwise.nil
  set I := instanceOf S [] chrono with hI
  have hfeas := alg.feasible I
  have hinit : (alg I).initialCache = C0 := hfeas.initialCache
  set past := (alg I).events.filter fun e => decide (e.time ≤ (0 : Time)) with hpast
  have hvalidAll := hfeas.validTransitions
  rw [hinit, filter_le_append_filter_gt hfeas.chronological 0, ← hpast] at hvalidAll
  have hvalid : Schedule.ValidTransitionsFrom C0 past := (validTransitions_append hvalidAll).1
  have hcap : ∀ e ∈ past, e.cacheAfter.card ≤ S.k := fun e he =>
    hfeas.capacity e (List.mem_of_mem_filter he)
  have hgood0 : VGood S.V S.k C0 C0 := ⟨Finset.inter_subset_left, hC0V, hC0card⟩
  obtain ⟨v1, v2, -, -, -, -⟩ := vrun_spec (V := S.V) (k := S.k) past ⟨C0, C0, ∅⟩ hgood0
    hvalid hcap
  set W := (vrun S.V ⟨C0, C0, ∅⟩ past).W with hW
  have hvgood : VGood S.V S.k (realCache C0 past) W := by
    have := v1
    rw [v2] at this
    exact this
  have hholes : (S.V \ W).card = 4 := by
    rw [Finset.card_sdiff_of_subset hvgood.2.1, S.hV, hvgood.2.2]
    omega
  obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq (s := S.V \ W) (n := 3)
    (by omega)
  have hHV : H ⊆ S.V := hHsub.trans Finset.sdiff_subset
  set C := S.V \ H with hC
  have hCcard : C.card = S.k + 1 := by
    rw [hC, Finset.card_sdiff_of_subset hHV, S.hV, hHcard]
    omega
  have hwit : ∀ z ∈ C, WitN S [] 0 (insert z H) ∅ S.k := by
    intro z hz
    obtain ⟨hzV, hzH⟩ := Finset.mem_sdiff.mp hz
    have hK : (S.V \ insert z H).card = S.k := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset hzV hHV), S.hV,
        Finset.card_insert_of_notMem hzH, hHcard]
      omega
    obtain ⟨moves, hmv, htime, hlen, hcache⟩ := exists_moves_to _ C0 (S.V \ insert z H)
      (by rw [hC0card, hK]) rfl
    refine ⟨moves, hmv, ?_, fun mv h => (htime mv h).le, ?_, hcache, fun r hr => absurd hr.1 (by simp)⟩
    · exact List.Pairwise.imp_of_mem (R := fun _ _ => True)
        (fun ha hb _ => by rw [htime _ ha, htime _ hb])
        (List.pairwise_of_forall fun _ _ => trivial)
    · rw [hlen]
      exact (Finset.card_le_card Finset.sdiff_subset).trans hK.le
  refine ⟨{
    specs := []
    chrono := chrono
    clock := 0
    clock_lt := zero_lt_one
    arrival_le := by simp
    deadline_cases := by simp
    page_mem := by simp
    past := past
    past_eq := rfl
    W := W
    needy := S.V \ W
    vgood := hvgood
    needy_sub := Finset.Subset.refl _
    pending := fun p hp hneedy => absurd hp hneedy
    H := H
    C := C
    D := fun _ => .all ∅
    B := S.k
    mode := .normal
    inv := {
      H_sub := hHV
      H_card := hHcard
      C_sub := Finset.Subset.refl _
      C_ne := Finset.card_pos.mp (by omega)
      wf := fun _ _ => trivial
      supp := fun _ _ => Finset.empty_subset _
      clean := fun _ _ => Finset.disjoint_empty_left _
      wit := fun z hz T hT => by
        rcases hT with rfl | h
        · simpa using hwit z hz
        · obtain ⟨x, hx⟩ := h.1
          exact absurd (h.2 hx) (Finset.notMem_empty x) }
    rounds := 0
    rounds_le := by simp [bonus]
    potential := by
      simp only [phi]
      have : Gamma H C W (fun _ => Shape.all ∅) := by
        right; left
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        exact ⟨z, hz, rfl⟩
      rw [if_pos this, hCcard]
      push_cast
      nlinarith [S.hk] }, rfl⟩

end
end PagingWithDelay.NonclairvoyantLowerBound
