import Proofs.NonclairvoyantLowerBound.Specs

/-!
# A full virtual cache for an arbitrary algorithm

The write-up assumes a full cache. The adversary instead reads the algorithm
through a cache `W ⊆ V` of exactly `k` pages containing every page of `V` the
algorithm holds; every virtual fetch is a real one.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- Drop one page of `W` outside `A`, if there is one. -/
def dropOne (W A : Finset Page) : Finset Page :=
  if h : (W \ A).Nonempty then W.erase h.choose else W

/-- The real cache, the virtual cache, and the pages virtually fetched so far. -/
structure VState (Page : Type*) where
  real : Finset Page
  W : Finset Page
  F : Finset Page

/-- One real event, read through the virtual cache. -/
def vstep (V : Finset Page) (st : VState Page) (e : FetchEvent Page) : VState Page :=
  if e.fetched ∈ V ∧ e.fetched ∉ st.W then
    ⟨e.cacheAfter, insert e.fetched (dropOne st.W e.cacheAfter), insert e.fetched st.F⟩
  else ⟨e.cacheAfter, st.W, st.F⟩

/-- A list of real events, read through the virtual cache. -/
def vrun (V : Finset Page) (st : VState Page) (events : List (FetchEvent Page)) : VState Page :=
  events.foldl (vstep V) st

/-- `W` is a full cache of `V` containing every page of `V` the algorithm holds. -/
def VGood (V : Finset Page) (k : ℕ) (real W : Finset Page) : Prop :=
  real ∩ V ⊆ W ∧ W ⊆ V ∧ W.card = k

theorem vstep_spec {V : Finset Page} {k : ℕ} {st : VState Page} {e : FetchEvent Page}
    (hgood : VGood V k st.real st.W) (hmem : e.fetched ∈ e.cacheAfter)
    (hdiff : e.cacheAfter \ st.real = {e.fetched}) (hcap : e.cacheAfter.card ≤ k) :
    VGood V k (vstep V st e).real (vstep V st e).W ∧
      (vstep V st e).real = e.cacheAfter ∧
      (vstep V st e).W ⊆ st.W ∪ (vstep V st e).F ∧
      st.F ⊆ (vstep V st e).F ∧
      (vstep V st e).F.card ≤ st.F.card + 1 ∧
      (e.fetched ∈ V → e.fetched ∉ st.W → e.fetched ∈ (vstep V st e).F) := by
  obtain ⟨hsub, hWV, hcard⟩ := hgood
  have hA : ∀ p ∈ e.cacheAfter, p ≠ e.fetched → p ∈ st.real := by
    intro p hp hne
    by_contra hnot
    have : p ∈ e.cacheAfter \ st.real := Finset.mem_sdiff.mpr ⟨hp, hnot⟩
    rw [hdiff] at this
    exact hne (Finset.mem_singleton.mp this)
  by_cases hcase : e.fetched ∈ V ∧ e.fetched ∉ st.W
  · obtain ⟨hxV, hxW⟩ := hcase
    have hne : (st.W \ e.cacheAfter).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hsub' : st.W ⊆ e.cacheAfter.erase e.fetched := fun p hp =>
        Finset.mem_erase.mpr ⟨fun h => hxW (h ▸ hp), hempty hp⟩
      have := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hmem] at this
      have hpos : 0 < k := by
        by_contra h0
        have : e.cacheAfter.card = 0 := by omega
        exact Finset.card_ne_zero_of_mem hmem this
      omega
    have hy := Finset.mem_sdiff.mp hne.choose_spec
    have hdrop : dropOne st.W e.cacheAfter = st.W.erase hne.choose := by
      simp [dropOne, hne]
    rw [show vstep V st e = ⟨e.cacheAfter, insert e.fetched (st.W.erase hne.choose),
      insert e.fetched st.F⟩ by simp [vstep, hxV, hxW, hdrop]]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_, Finset.subset_insert _ _, ?_, fun _ _ =>
      Finset.mem_insert_self _ _⟩
    · intro p hp
      rw [Finset.mem_inter] at hp
      by_cases hpx : p = e.fetched
      · exact hpx ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => ?_, ?_⟩)
        · exact hy.2 (h ▸ hp.1)
        · exact hsub (Finset.mem_inter.mpr ⟨hA p hp.1 hpx, hp.2⟩)
    · exact Finset.insert_subset hxV ((Finset.erase_subset _ _).trans hWV)
    · rw [Finset.card_insert_of_notMem (fun h => hxW (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hy.1, hcard]
      have : 0 < k := hcard ▸ Finset.card_pos.mpr ⟨_, hy.1⟩
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hp)
    · exact (Finset.card_insert_le _ _)
  · rw [show vstep V st e = ⟨e.cacheAfter, st.W, st.F⟩ by simp [vstep, hcase]]
    refine ⟨⟨?_, hWV, hcard⟩, rfl, Finset.subset_union_left, Finset.Subset.refl _, by simp,
      fun hxV hxW => absurd ⟨hxV, hxW⟩ hcase⟩
    intro p hp
    rw [Finset.mem_inter] at hp
    by_cases hpx : p = e.fetched
    · subst hpx
      by_contra hnot
      exact hcase ⟨hp.2, hnot⟩
    · exact hsub (Finset.mem_inter.mpr ⟨hA p hp.1 hpx, hp.2⟩)

/-- **The virtual cache over a list of events.** -/
theorem vrun_spec {V : Finset Page} {k : ℕ} :
    ∀ (events : List (FetchEvent Page)) (st : VState Page),
      VGood V k st.real st.W →
      Schedule.ValidTransitionsFrom st.real events →
      (∀ e ∈ events, e.cacheAfter.card ≤ k) →
      VGood V k (vrun V st events).real (vrun V st events).W ∧
        (vrun V st events).real = realCache st.real events ∧
        (vrun V st events).W ⊆ st.W ∪ (vrun V st events).F ∧
        st.F ⊆ (vrun V st events).F ∧
        (vrun V st events).F.card ≤ st.F.card + events.length ∧
        (∀ p ∈ V, p ∉ st.W → (∃ e ∈ events, e.fetched = p) → p ∈ (vrun V st events).F) := by
  intro events
  induction events with
  | nil =>
      intro st hgood _ _
      exact ⟨hgood, rfl, Finset.subset_union_left, Finset.Subset.refl _, by simp [vrun],
        by simp⟩
  | cons e rest ih =>
      intro st hgood hvalid hcap
      obtain ⟨hmem, hdiff, hrest⟩ := hvalid
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ :=
        vstep_spec (V := V) hgood hmem hdiff (hcap e List.mem_cons_self)
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (vstep V st e) g1 (g2 ▸ hrest)
        fun e' he' => hcap e' (List.mem_cons_of_mem _ he')
      simp only [vrun, List.foldl_cons] at i1 i2 i3 i4 i5 i6 ⊢
      refine ⟨i1, by rw [i2, g2]; rfl, ?_, g4.trans i4, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp (i3 hp) with hp | hp
        · rcases Finset.mem_union.mp (g3 hp) with hp | hp
          · exact Finset.mem_union_left _ hp
          · exact Finset.mem_union_right _ (i4 hp)
        · exact Finset.mem_union_right _ hp
      · simp only [List.length_cons]
        omega
      · intro p hpV hpW ⟨e', he', hfetch⟩
        by_cases hW' : p ∈ (vstep V st e).W
        · rcases Finset.mem_union.mp (g3 hW') with h | h
          · exact absurd h hpW
          · exact i4 h
        · rcases List.mem_cons.mp he' with rfl | he'
          · subst hfetch
            exact i4 (g6 hpV hpW)
          · exact i6 p hpV hW' ⟨e', he', hfetch⟩

end
end PagingWithDelay.NonclairvoyantLowerBound
