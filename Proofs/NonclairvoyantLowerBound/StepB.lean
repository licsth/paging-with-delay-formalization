import Proofs.NonclairvoyantLowerBound.Steps

/-!
# Step B: forcing a page of `H` when one candidate is left

With `𝒞 = {q}`, the adversary forces `a ∈ H`, with `{a} ∈ D_q` if possible,
pays one unit and replaces `a` by `q` in `H` (Lemma `lem:pay`).
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- **Step B.** -/
theorem stepB {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) (hmode : run.mode = .normal)
    (hHW : run.H ∩ run.W = ∅) {q : Page} (hq : q ∈ S.V \ run.W) (hqH : q ∉ run.H)
    (hC : run.C = {q}) {a : Page} (haH : a ∈ run.H)
    (hchoice : (run.D q).Mem {a} ∨ (run.D q).IsEmpty) :
    ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  classical
  have inv := run.invN hmode
  have hqC : q ∈ run.C := hC ▸ Finset.mem_singleton_self q
  obtain ⟨hqV, hqW⟩ := Finset.mem_sdiff.mp hq
  have hHV := inv.H_sub
  have haV : a ∈ S.V := hHV haH
  have haW : a ∉ run.W := fun h =>
    Finset.notMem_empty a (hHW ▸ Finset.mem_inter.mpr ⟨haH, h⟩)
  have hxW : ∀ x ∈ run.H, x ∉ run.W := fun x hx h =>
    Finset.notMem_empty x (hHW ▸ Finset.mem_inter.mpr ⟨hx, h⟩)
  have haq : a ≠ q := fun h => hqH (h ▸ haH)
  have hWV : run.W ⊆ S.V := run.vgood.2.1
  obtain ⟨st⟩ := round nonclairvoyant run (some a) fun p hp => by
    cases Option.some.inj hp
    exact Finset.mem_sdiff.mpr ⟨haV, haW⟩
  have haF : a ∈ st.F := st.forced a rfl
  set H' := insert q (run.H.erase a) with hH'
  set added : Prop := (run.D q).Mem {a} with hadded
  set C' := if added then insert a run.W else run.W with hC'
  set rest := (run.D q).support.erase a with hrest
  set E := st.F ∩ H' with hE
  set D' : Page → Shape Page := fun z =>
    if z = a then (Shape.all rest).eraseSet E else (Shape.all H').eraseSet E with hD'
  have hD'a : D' a = (Shape.all rest).eraseSet E := by simp [hD']
  have hD'z : ∀ z, z ≠ a → D' z = (Shape.all H').eraseSet E := fun z hz => by simp [hD', hz]
  have haH' : a ∉ H' := by simp [hH', haq]
  have hqH' : q ∈ H' := Finset.mem_insert_self _ _
  have hH'W : ∀ x ∈ H', x ∉ run.W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hqW
    · exact hxW x (Finset.mem_of_mem_erase hx)
  have hH'sub : H' ⊆ insert q run.H :=
    Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  have hrestH' : rest ⊆ H' :=
    (Finset.erase_subset_erase _ (inv.supp q hqC)).trans (Finset.subset_insert _ _)
  have hH'card : H'.card = 3 := by
    rw [hH', Finset.card_insert_of_notMem (by simp [hqH]), Finset.card_erase_of_mem haH,
      inv.H_card]
  have hsupp' : ∀ z, (D' z).support ⊆ H' \ E := by
    intro z
    by_cases hz : z = a
    · rw [hz, hD'a]
      exact (Shape.support_eraseSet _ _).trans (Finset.sdiff_subset_sdiff hrestH' (Finset.Subset.refl _))
    · rw [hD'z z hz]
      exact Shape.support_eraseSet _ _
  have hCmem : ∀ z ∈ C', z = a ∧ added ∨ z ∈ run.W := by
    intro z hz
    by_cases hadd : added
    · rw [hC', if_pos hadd] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inl ⟨rfl, hadd⟩
      · exact Or.inr hz
    · rw [hC', if_neg hadd] at hz
      exact Or.inr hz
  have hWC' : run.W ⊆ C' := by
    intro z hz
    by_cases hadd : added
    · rw [hC', if_pos hadd]; exact Finset.mem_insert_of_mem hz
    · rw [hC', if_neg hadd]; exact hz
  have hclean_q := inv.clean q hqC
  refine st.toRun H' C' D' (run.B + 1) .normal
    ⟨?_, hH'card, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · exact Finset.insert_subset hqV ((Finset.erase_subset _ _).trans hHV)
  · intro z hz
    rcases hCmem z hz with ⟨rfl, -⟩ | hz
    · exact Finset.mem_sdiff.mpr ⟨haV, haH'⟩
    · exact Finset.mem_sdiff.mpr ⟨hWV hz, fun h => hH'W z h hz⟩
  · obtain ⟨w, hw⟩ := run.W_nonempty
    exact ⟨w, hWC' hw⟩
  · intro z _
    by_cases hz : z = a
    · rw [hz, hD'a]; exact (show (Shape.all rest).WF from trivial).eraseSet E
    · rw [hD'z z hz]; exact (show (Shape.all H').WF from trivial).eraseSet E
  · intro z _
    exact (hsupp' z).trans Finset.sdiff_subset
  · intro z _
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨hxH', hxE⟩ := Finset.mem_sdiff.mp (hsupp' z hx)
    exact st.hole_stays (hH'W x hxH') fun h => hxE (Finset.mem_inter.mpr ⟨h, hxH'⟩)
  · intro z hz T hT
    by_cases hza : z = a
    · -- the new candidate `a` inherits `D_q^{(a)}`
      subst hza
      have hadd : added := by
        rcases hCmem z hz with ⟨-, h⟩ | h
        · exact h
        · exact absurd h haW
      rw [hD'a] at hT
      have hT' : T = ∅ ∨ (Shape.all rest).Mem T :=
        hT.imp_right fun h => (Shape.mem_eraseSet.mp h).1
      have hTrest : T ⊆ rest := by
        rcases hT' with rfl | h
        · exact Finset.empty_subset _
        · exact h.2
      have hzT : z ∉ T := fun h => by simpa [hrest] using hTrest h
      have hmem : (run.D q).Mem (insert z T) := by
        rcases hT' with rfl | h
        · simpa using hadd
        · exact Shape.mem_insert_of_mem_singleton hadd h
      have hX : insert z H' = insert q run.H := by
        ext x
        simp only [hH', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨-, hx⟩)
          · exact Or.inr haH
          · exact Or.inl rfl
          · exact Or.inr hx
        · rintro (rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · by_cases hxz : x = z
            · exact Or.inl hxz
            · exact Or.inr (Or.inr ⟨hxz, hx⟩)
      have w := st.stay (T := insert z T) (T' := T)
        (fun x hx => Or.inl (Finset.mem_insert_of_mem hx)) ?_ ?_
        (inv.wit q hqC (insert z T) (Or.inr hmem))
      · rw [hX]
        rw [Finset.card_insert_of_notMem hzT] at w
        exact w.mono (fun _ h => h) (by omega)
      · intro p hp
        cases Option.some.inj hp
        refine Or.inr ⟨Finset.mem_insert_self _ _, fun h => ?_⟩
        exact Finset.disjoint_left.mp hclean_q
          (hadd.subset_support (Finset.mem_singleton_self _)) (Finset.mem_union_right _ h)
      · intro x hx hxT
        exfalso
        exact Finset.disjoint_left.mp hclean_q
          ((hTrest.trans (Finset.erase_subset _ _)) hxT) (Finset.mem_union_right _ hx)
    · -- a page the algorithm holds: pass through `T`, fetch `a` evicting `z`
      have hzW : z ∈ run.W := by
        rcases hCmem z hz with ⟨h, -⟩ | h
        · exact absurd h hza
        · exact h
      rw [hD'z z hza] at hT
      have hTH' : T ⊆ H' := by
        rcases hT with rfl | h
        · exact Finset.empty_subset _
        · exact (Shape.mem_eraseSet.mp h).1.2
      have haT : a ∉ T := fun h => haH' (hTH' h)
      set K := S.V \ insert q run.H
      have hzK : z ∈ K := Finset.mem_sdiff.mpr ⟨hWV hzW, by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hqW (h ▸ hzW), fun h => hxW z h hzW⟩⟩
      have hTK : ∀ p ∈ T.toList, p ∉ K := fun p hp hpK =>
        (Finset.mem_sdiff.mp hpK).2 (hH'sub (hTH' (Finset.mem_toList.mp hp)))
      have haK : a ∉ K := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem haH)
      have hnodup : (T.toList ++ [a]).Nodup :=
        List.nodup_append.mpr ⟨Finset.nodup_toList T, List.nodup_singleton a, by
          intro x hx y hy
          rw [List.mem_singleton.mp hy]
          exact fun h => haT (h ▸ Finset.mem_toList.mp hx)⟩
      obtain ⟨hvalid, hcache⟩ := cacheAfter_chain st.t hzK hTK haK hnodup
      have hcover : ∀ x, (x ∉ insert z H' ∨ x ∈ T) →
          x ∉ insert q run.H ∨ x ∈ (∅ : Finset Page) ∨ x ∈ T.toList ++ [a] := by
        intro x hx
        rcases hx with hx | hx
        · by_cases hxa : x = a
          · exact Or.inr (Or.inr (by simp [hxa]))
          · refine Or.inl fun hmem => hx ?_
            rcases Finset.mem_insert.mp hmem with rfl | hxH
            · exact Finset.mem_insert_of_mem hqH'
            · exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hxH⟩))
        · exact Or.inr (Or.inr (List.mem_append_left _ (Finset.mem_toList.mpr hx)))
      have w := st.transport (insert q run.H) ∅ (insert z H') T (T.toList ++ [a]) run.B z
        (fun x _ hx => hcover x hx) ?_ (fun x _ hx => (hcover x hx).imp_right
          fun h => h.resolve_left (Finset.notMem_empty x)) hvalid
        (by simpa using inv.wit q hqC ∅ (Or.inl rfl))
      · rw [hcache] at w
        have hcacheEq : insert a (K.erase z) = S.V \ insert z H' := by
          ext x
          simp only [K, hH', Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, not_or]
          constructor
          · rintro (rfl | ⟨hxz, hxV, hxq, hxH⟩)
            · exact ⟨haV, fun h => hza h.symm, haq, fun h => h.1 rfl⟩
            · exact ⟨hxV, hxz, hxq, fun h => hxH h.2⟩
          · rintro ⟨hxV, hxz, hxq, hxH⟩
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hxz, hxV, hxq, fun h => hxH ⟨hxa, h⟩⟩
        rw [hcacheEq] at w
        refine w.mono (fun _ h => h) ?_
        simp only [List.length_append, Finset.length_toList, List.length_singleton]
        omega
      · intro p hp
        cases Option.some.inj hp
        exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_singleton_self _)))
  · have := Finset.card_pos.mpr ⟨a, haF⟩
    simp only [bonus, hmode]
    omega
  · -- the potential
    have hF1 : (1 : ℤ) ≤ st.F.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, haF⟩
    have hF2 : E.Nonempty → (2 : ℤ) ≤ st.F.card := by
      rintro ⟨y, hy⟩
      obtain ⟨hyF, hyH'⟩ := Finset.mem_inter.mp hy
      have : 1 < st.F.card := Finset.one_lt_card.mpr
        ⟨a, haF, y, hyF, fun h => haH' (h ▸ hyH')⟩
      omega
    have hCcard : run.C.card = 1 := by rw [hC, Finset.card_singleton]
    have hWcard : run.W.card = S.k := run.vgood.2.2
    have hΓold : ((run.D q).IsEmpty ∨ ∃ x, (run.D q).IsSingle x) →
        Gamma run.H run.C run.W run.D := by
      rintro (h | ⟨x, h⟩)
      · exact Or.inr (Or.inl ⟨q, hqC, h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨q, x, hC, h⟩))
    have hΓnew : Gamma H' C' st.W D' → E.Nonempty ∨ (added ∧ rest = ∅) := by
      intro hG
      by_contra hcon
      push_neg at hcon
      obtain ⟨hEn, hcon⟩ := hcon
      have hEe : E = ∅ := hEn
      have hD'a' : D' a = Shape.all rest := by rw [hD'a, hEe, Shape.eraseSet_empty]
      have hD'z' : ∀ z, z ≠ a → D' z = Shape.all H' := fun z hz => by
        rw [hD'z z hz, hEe, Shape.eraseSet_empty]
      have hH'single : ∀ x, ¬ H' = {x} := fun x h => by
        have := congrArg Finset.card h
        rw [hH'card, Finset.card_singleton] at this
        omega
      rcases hG with ⟨x, hx⟩ | ⟨z, hz, he⟩ | ⟨s', hs', x, hsx, z, hz, hzs, hnot⟩ |
          ⟨s', x, hCs, hsx⟩
      · obtain ⟨hxH', hxW⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp (st.W_sub hxW) with h | h
        · exact hH'W x hxH' h
        · have : x ∈ E := Finset.mem_inter.mpr ⟨h, hxH'⟩
          rw [hEe] at this
          exact Finset.notMem_empty x this
      · by_cases hza : z = a
        · subst hza
          rw [hD'a'] at he
          have hadd : added := by
            rcases hCmem z hz with ⟨-, h⟩ | h
            · exact h
            · exact absurd h haW
          obtain ⟨y, hy⟩ := hcon hadd
          have : y ∈ (∅ : Finset Page) := (show rest = ∅ from he) ▸ hy
          exact Finset.notMem_empty y this
        · rw [hD'z' z hza] at he
          have : q ∈ (∅ : Finset Page) := he ▸ hqH'
          exact Finset.notMem_empty q this
      · by_cases hsa : s' = a
        · subst hsa
          rw [hD'a'] at hsx
          have hzs' : z ≠ s' := hzs
          rw [hD'z' z hzs'] at hnot
          apply hnot
          rw [Shape.mem_singleton_all]
          exact hrestH' (hsx ▸ Finset.mem_singleton_self x)
        · rw [hD'z' s' hsa] at hsx
          exact hH'single x hsx
      · by_cases hsa : s' = a
        · subst hsa
          obtain ⟨w, hw⟩ := run.W_nonempty
          have := hWC' hw
          rw [hCs, Finset.mem_singleton] at this
          exact haW (this ▸ hw)
        · rw [hD'z' s' hsa] at hsx
          exact hH'single x hsx
    rw [hmode]
    simp only [phi]
    push_cast
    by_cases hadd : added
    · have hC'card : C'.card = S.k + 1 := by
        rw [hC', if_pos hadd, Finset.card_insert_of_notMem haW, hWcard]
      rw [hC'card, hCcard]
      by_cases hr : rest = ∅
      · have hG : Gamma run.H run.C run.W run.D :=
          hΓold (Or.inr ⟨a, Shape.isSingle_of_erase hadd hr⟩)
        rw [if_pos hG]
        split_ifs <;> push_cast <;> linarith
      · have hG' : Gamma H' C' st.W D' → E.Nonempty := fun h =>
          (hΓnew h).resolve_right fun h' => hr h'.2
        split_ifs with h1 h2 h2
        · have := hF2 (hG' h1); push_cast; linarith
        · have := hF2 (hG' h1); push_cast; linarith
        · push_cast; linarith
        · push_cast; linarith
    · have hempty : (run.D q).IsEmpty := hchoice.resolve_left hadd
      have hC'card : C'.card = S.k := by rw [hC', if_neg hadd, hWcard]
      rw [hC'card, hCcard, if_pos (hΓold (Or.inl hempty))]
      have hG' : Gamma H' C' st.W D' → E.Nonempty := fun h =>
        (hΓnew h).resolve_right fun h' => hadd h'.1
      split_ifs with h1
      · have := hF2 (hG' h1); push_cast; linarith
      · push_cast; linarith

end
end PagingWithDelay.NonclairvoyantLowerBound
