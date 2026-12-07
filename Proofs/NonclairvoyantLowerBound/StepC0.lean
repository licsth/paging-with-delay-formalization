import Proofs.NonclairvoyantLowerBound.Steps

/-!
# Step C, first round

With `𝒞 = {q, s}`, `D_s = {{a}}` and `{a} ∈ D_q`, the adversary forces `a`, pays
one unit and replaces `a` by `s` in `H`. This sets up the upper and lower
schedules of the write-up's Table 1.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- **Step C, first round.** -/
theorem stepC0 {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) (hmode : run.mode = .normal)
    (hHW : run.H ∩ run.W = ∅) {q : Page} (hq : q ∈ S.V \ run.W) (hqH : q ∉ run.H)
    (hunique : ∀ x ∈ S.V \ run.W, x ∉ run.H → x = q)
    {s a : Page} (hC : run.C = {q, s}) (hqs : q ≠ s) (hsing : (run.D s).IsSingle a)
    (hqa : (run.D q).Mem {a}) :
    ∃ next : Run alg S, next.rounds = run.rounds + 1 := by
  classical
  have inv := run.invN hmode
  have hqC : q ∈ run.C := by rw [hC]; simp
  have hsC : s ∈ run.C := by rw [hC]; simp
  obtain ⟨hqV, hqW⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hsV, hsH⟩ := Finset.mem_sdiff.mp (inv.C_sub hsC)
  have hHV := inv.H_sub
  have hxW : ∀ x ∈ run.H, x ∉ run.W := fun x hx h =>
    Finset.notMem_empty x (hHW ▸ Finset.mem_inter.mpr ⟨hx, h⟩)
  have hsW : s ∈ run.W := by
    by_contra h
    exact hqs (hunique s (Finset.mem_sdiff.mpr ⟨hsV, h⟩) hsH).symm
  have hsa : (run.D s).Mem {a} := hsing.mem
  have haH : a ∈ run.H := inv.supp s hsC (hsa.subset_support (Finset.mem_singleton_self a))
  have haV : a ∈ S.V := hHV haH
  have haW : a ∉ run.W := hxW a haH
  have haq : a ≠ q := fun h => hqH (h ▸ haH)
  have has : a ≠ s := fun h => hsH (h ▸ haH)
  have hWV : run.W ⊆ S.V := run.vgood.2.1
  have hWH : ∀ z ∈ run.W, z ∉ run.H := fun z hz h => hxW z h hz
  have haneedy : a ∉ run.needy := fun h => Finset.disjoint_left.mp (inv.clean s hsC)
    (hsa.subset_support (Finset.mem_singleton_self a)) (Finset.mem_union_right _ h)
  have haneedy' : a ∉ run.needy := haneedy
  obtain ⟨st⟩ := round nonclairvoyant run (some a) fun p hp => by
    cases Option.some.inj hp
    exact Finset.mem_sdiff.mpr ⟨haV, haW⟩
  have haF : a ∈ st.F := st.forced a rfl
  set H' := insert s (run.H.erase a) with hH'
  set C' := insert q (insert a (run.W.erase s)) with hC'
  set E := st.F ∩ run.H.erase a with hE
  set D' : Page → Shape Page := fun z =>
    if z = q then (Shape.all (run.H.erase a)).eraseSet E
    else if z = a then (Shape.pin s H').eraseSet E else (Shape.all H').eraseSet E with hD'
  have hD'q : D' q = (Shape.all (run.H.erase a)).eraseSet E := by simp [hD']
  have hD'a : D' a = (Shape.pin s H').eraseSet E := by simp [hD', haq]
  have hD'z : ∀ z, z ≠ q → z ≠ a → D' z = (Shape.all H').eraseSet E := fun z h1 h2 => by
    simp [hD', h1, h2]
  set debt : Bool := decide (q ∉ st.F) with hdebt
  set dirty : Bool := decide E.Nonempty with hdirty
  have hsnot : s ∉ run.H.erase a := fun h => hsH (Finset.mem_of_mem_erase h)
  have hH'erase : H'.erase s = run.H.erase a := by
    rw [hH', Finset.erase_insert hsnot]
  have hsH' : s ∈ H' := Finset.mem_insert_self _ _
  have haH' : a ∉ H' := by simp [hH', has]
  have hqH' : q ∉ H' := by simp [hH', hqs, hqH]
  have hH'card : H'.card = 3 := by
    rw [hH', Finset.card_insert_of_notMem hsnot, Finset.card_erase_of_mem haH, inv.H_card]
  have heraseH' : run.H.erase a ⊆ H' := Finset.subset_insert _ _
  have hsupp' : ∀ z, (D' z).support ⊆ H' \ E := by
    intro z
    by_cases hzq : z = q
    · rw [hzq, hD'q]
      exact (Shape.support_eraseSet _ _).trans
        (Finset.sdiff_subset_sdiff heraseH' (Finset.Subset.refl _))
    · by_cases hza : z = a
      · rw [hza, hD'a]; exact Shape.support_eraseSet _ _
      · rw [hD'z z hzq hza]; exact Shape.support_eraseSet _ _
  have hCmem : ∀ z ∈ C', z = q ∨ z = a ∨ (z ∈ run.W ∧ z ≠ s) := by
    intro z hz
    simp only [hC', Finset.mem_insert, Finset.mem_erase] at hz
    tauto
  -- the cache `K` of the schedules for `(s, ·)` and passing through from there
  set Ks := S.V \ insert s run.H with hKs
  have hcoverU : ∀ (z : Page) (T : Finset Page), T ⊆ run.H.erase a → ∀ x,
      (x ∉ insert z H' ∨ x ∈ T ∪ qset q debt) →
      x ∉ insert s run.H ∨ x ∈ (∅ : Finset Page) ∨ x ∈ T.toList ++ [a] := by
    intro z T hT x hx
    rcases hx with hx | hx
    · by_cases hxa : x = a
      · exact Or.inr (Or.inr (by simp [hxa]))
      · refine Or.inl fun hmem => hx ?_
        rcases Finset.mem_insert.mp hmem with rfl | hxH
        · exact Finset.mem_insert_of_mem hsH'
        · exact Finset.mem_insert_of_mem (heraseH' (Finset.mem_erase.mpr ⟨hxa, hxH⟩))
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Or.inr (Or.inr (List.mem_append_left _ (Finset.mem_toList.mpr hx)))
      · have hxq : x = q := by
          simp only [qset] at hx
          split at hx
          · exact Finset.mem_singleton.mp hx
          · exact absurd hx (Finset.notMem_empty x)
        subst hxq
        refine Or.inl fun hmem => ?_
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hqs h
        · exact hqH h
  have hupper : ∀ z, z ≠ a → z ∈ Ks → ∀ T, T ⊆ run.H.erase a →
      WitN S st.specs st.t (insert z H') (T ∪ qset q debt) (run.B + 1 + T.card) := by
    intro z hza hzK T hT
    have haT : a ∉ T := fun h => by simpa using hT h
    have hTK : ∀ p ∈ T.toList, p ∉ Ks := fun p hp hpK =>
      (Finset.mem_sdiff.mp hpK).2
        (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (hT (Finset.mem_toList.mp hp))))
    have haK : a ∉ Ks := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem haH)
    have hnodup : (T.toList ++ [a]).Nodup :=
      List.nodup_append.mpr ⟨Finset.nodup_toList T, List.nodup_singleton a, by
        intro x hx y hy
        rw [List.mem_singleton.mp hy]
        exact fun h => haT (h ▸ Finset.mem_toList.mp hx)⟩
    obtain ⟨hvalid, hcache⟩ := cacheAfter_chain st.t hzK hTK haK hnodup
    have w := st.transport (insert s run.H) ∅ (insert z H') (T ∪ qset q debt)
      (T.toList ++ [a]) run.B z (fun x _ hx => hcoverU z T hT x hx)
      (fun p hp => by
        cases Option.some.inj hp
        exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_singleton_self _))))
      (fun x _ hx => (hcoverU z T hT x hx).imp_right
        fun h => h.resolve_left (Finset.notMem_empty x)) hvalid
      (by simpa using inv.wit s hsC ∅ (Or.inl rfl))
    rw [hcache] at w
    have hcacheEq : insert a (Ks.erase z) = S.V \ insert z H' := by
      obtain ⟨hzV, hzX⟩ := Finset.mem_sdiff.mp hzK
      simp only [Finset.mem_insert, not_or] at hzX
      ext x
      simp only [hKs, hH', Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, not_or]
      constructor
      · rintro (rfl | ⟨hxz, hxV, hxs, hxH⟩)
        · exact ⟨haV, fun h => hza h.symm, has, fun h => h.1 rfl⟩
        · exact ⟨hxV, hxz, hxs, fun h => hxH h.2⟩
      · rintro ⟨hxV, hxz, hxs, hxH⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxz, hxV, hxs, fun h => hxH ⟨hxa, h⟩⟩
    rw [hcacheEq] at w
    refine w.mono (fun _ h => h) ?_
    simp only [List.length_append, Finset.length_toList, List.length_singleton]
    omega
  -- the lower schedules start from the schedules for `(q, ·)`
  set Kq := S.V \ insert q run.H with hKq
  have hlowerW : ∀ z ∈ run.W,
      WitN S st.specs st.t (insert q (insert z (H'.erase s))) ∅ (run.B + 1) := by
    intro z hzW
    rw [hH'erase]
    have hzK : z ∈ Kq := Finset.mem_sdiff.mpr ⟨hWV hzW, by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hqW (h ▸ hzW), hWH z hzW⟩⟩
    have haK : a ∉ Kq := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem haH)
    obtain ⟨hvalid, hcache⟩ := cacheAfter_chain (T := []) st.t hzK (by simp) haK (by simp)
    have hcover : ∀ x, (x ∉ insert q (insert z (run.H.erase a)) ∨ x ∈ (∅ : Finset Page)) →
        x ∉ insert q run.H ∨ x ∈ (∅ : Finset Page) ∨ x ∈ ([] ++ [a] : List Page) := by
      intro x hx
      rcases hx with hx | hx
      · by_cases hxa : x = a
        · exact Or.inr (Or.inr (by simp [hxa]))
        · refine Or.inl fun hmem => hx ?_
          rcases Finset.mem_insert.mp hmem with rfl | hxH
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hxa, hxH⟩))
      · exact absurd hx (Finset.notMem_empty x)
    have w := st.transport (insert q run.H) ∅ (insert q (insert z (run.H.erase a))) ∅
      ([] ++ [a]) run.B z (fun x _ hx => hcover x hx)
      (fun p hp => by
        cases Option.some.inj hp
        exact Or.inr (Or.inr (by simp)))
      (fun x _ hx => (hcover x hx).imp_right
        fun h => h.resolve_left (Finset.notMem_empty x)) hvalid
      (by simpa using inv.wit q hqC ∅ (Or.inl rfl))
    rw [hcache] at w
    have hcacheEq : insert a (Kq.erase z) = S.V \ insert q (insert z (run.H.erase a)) := by
      have hzq : z ≠ q := fun h => hqW (h ▸ hzW)
      have hza : z ≠ a := fun h => haW (h ▸ hzW)
      ext x
      simp only [hKq, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, not_or]
      constructor
      · rintro (rfl | ⟨hxz, hxV, hxq, hxH⟩)
        · exact ⟨haV, haq, fun h => hza h.symm, fun h => h.1 rfl⟩
        · exact ⟨hxV, hxq, hxz, fun h => hxH h.2⟩
      · rintro ⟨hxV, hxq, hxz, hxH⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxz, hxV, hxq, fun h => hxH ⟨hxa, h⟩⟩
    rw [hcacheEq] at w
    simpa using w
  -- the invariant inside Step C
  have hclean : ∀ x ∈ H', x ≠ s → x ∉ E → x ∉ st.W ∪ st.needy := by
    intro x hx hxs hxE
    have hxH : x ∈ run.H.erase a := by
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxs
      · exact h
    exact st.hole_stays (hxW x (Finset.mem_of_mem_erase hxH))
      fun h => hxE (Finset.mem_inter.mpr ⟨h, hxH⟩)
  refine st.toRun H' C' D' (run.B + 1) (.stepC a s q debt dirty)
    { H_sub := Finset.insert_subset hsV ((Finset.erase_subset _ _).trans hHV)
      H_card := hH'card
      s_mem := hsH'
      a_mem := haV
      a_not := haH'
      q_mem := hqV
      q_not := hqH'
      a_ne_q := haq
      C_sub := ?_
      q_C := Finset.mem_insert_self _ _
      wf := ?_
      supp := fun z _ => (hsupp' z).trans Finset.sdiff_subset
      supp_q := ?_
      clean := ?_
      tidy := ?_
      owed := ?_
      upper := ?_
      lower := ?_ } ?_ ?_
  · intro z hz
    rcases hCmem z hz with rfl | rfl | ⟨hzW, hzs⟩
    · exact Finset.mem_sdiff.mpr ⟨hqV, hqH'⟩
    · exact Finset.mem_sdiff.mpr ⟨haV, haH'⟩
    · refine Finset.mem_sdiff.mpr ⟨hWV hzW, fun h => ?_⟩
      rcases Finset.mem_insert.mp h with h | h
      · exact hzs h
      · exact hWH z hzW (Finset.mem_of_mem_erase h)
  · intro z _
    by_cases hzq : z = q
    · rw [hzq, hD'q]; exact (show (Shape.all (run.H.erase a)).WF from trivial).eraseSet E
    · by_cases hza : z = a
      · rw [hza, hD'a]; exact (show (Shape.pin s H').WF from hsH').eraseSet E
      · rw [hD'z z hzq hza]; exact (show (Shape.all H').WF from trivial).eraseSet E
  · rw [hH'erase, hD'q]
    exact (Shape.support_eraseSet _ _).trans Finset.sdiff_subset
  · intro z _
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨hxsupp, hxs⟩ := (Finset.mem_erase.mp hx).symm
    obtain ⟨hxH', hxE⟩ := Finset.mem_sdiff.mp (hsupp' z hxsupp)
    exact hclean x hxH' hxs hxE
  · intro hd
    have hEe : E = ∅ := by
      simp only [hdirty, decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty] at hd
      exact hd
    refine ⟨fun z _ hzq hza => by rw [hD'z z hzq hza, hEe, Shape.eraseSet_empty], ?_,
      fun _ => by rw [hD'a, hEe, Shape.eraseSet_empty], ?_⟩
    · rw [hD'q, hEe, Shape.eraseSet_empty, hH'erase]
    · rw [hH'erase, Finset.disjoint_left]
      intro x hx hxW'
      have hxF : x ∉ st.F := fun h => by
        have : x ∈ E := Finset.mem_inter.mpr ⟨h, hx⟩
        rw [hEe] at this
        exact Finset.notMem_empty x this
      exact st.hole_stays (hxW x (Finset.mem_of_mem_erase hx)) hxF
        (Finset.mem_union_left _ hxW')
  · intro hd
    have hqF : q ∉ st.F := by simpa [hdebt] using hd
    have := st.hole_stays hqW hqF
    exact ⟨fun h => this (Finset.mem_union_left _ h), fun h => this (Finset.mem_union_right _ h)⟩
  · intro z hz T hT
    rcases hCmem z hz with rfl | rfl | ⟨hzW, hzs⟩
    · -- the upper schedule for `q`
      have hTsub : T ⊆ run.H.erase a := by
        rcases hT with rfl | ⟨h, -⟩
        · exact Finset.empty_subset _
        · rw [hD'q] at h
          exact (Shape.mem_eraseSet.mp h).1.2
      exact hupper z haq.symm (Finset.mem_sdiff.mpr ⟨hqV, by simp [hqs, hqH]⟩) T hTsub
    · -- the upper schedule for `a` is the old schedule for `(s, {a})`
      have hT0 : T = ∅ := by
        rcases hT with h | ⟨h, hsT⟩
        · exact h
        · rw [hD'a] at h
          exact absurd (Shape.mem_eraseSet.mp h).1.1 hsT
      subst hT0
      have hX : insert z H' = insert s run.H := by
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
      have hqX : q ∉ insert s run.H := by simp [hqs, hqH]
      rw [hX]
      have w := st.stay (T := {z}) (T' := ∅ ∪ qset q debt) ?_ ?_ ?_
        (inv.wit s hsC {z} (Or.inr hsa))
      · simpa using w
      · intro x hx
        right
        simp only [qset, Finset.empty_union] at hx
        split at hx
        · rw [Finset.mem_singleton.mp hx]; exact hqX
        · exact absurd hx (Finset.notMem_empty x)
      · intro p hp
        cases Option.some.inj hp
        exact Or.inr ⟨Finset.mem_singleton_self _, haneedy⟩
      · intro x _ hx
        simp only [qset, Finset.empty_union] at hx
        split at hx
        · rw [Finset.mem_singleton.mp hx]; exact hqX
        · exact absurd hx (Finset.notMem_empty x)
    · -- an upper schedule for a page the algorithm holds
      have hza : z ≠ a := fun h => haW (h ▸ hzW)
      have hzq : z ≠ q := fun h => hqW (h ▸ hzW)
      have hTsub : T ⊆ run.H.erase a := by
        rcases hT with rfl | ⟨h, hsT⟩
        · exact Finset.empty_subset _
        · rw [hD'z z hzq hza] at h
          intro x hx
          have hxH' := (Shape.mem_eraseSet.mp h).1.2 hx
          rcases Finset.mem_insert.mp hxH' with rfl | h'
          · exact absurd hx hsT
          · exact h'
      exact hupper z hza (Finset.mem_sdiff.mpr ⟨hWV hzW, by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hzs, hWH z hzW⟩⟩) T hTsub
  · intro z hz hzq
    rcases hCmem z hz with rfl | rfl | ⟨hzW, -⟩
    · exact absurd rfl hzq
    · -- the lower schedule for `a` is the old schedule for `(q, {a})`
      have hX : insert q (insert z (H'.erase s)) = insert q run.H := by
        rw [hH'erase, Finset.insert_erase haH]
      rw [hX]
      have w := st.stay (T := {z}) (T' := ∅) (by simp) ?_ (by simp)
        (inv.wit q hqC {z} (Or.inr hqa))
      · simpa using w
      · intro p hp
        cases Option.some.inj hp
        exact Or.inr ⟨Finset.mem_singleton_self _, haneedy⟩
    · exact hlowerW z hzW
  · -- rounds
    have h1 : 1 ≤ st.F.card := Finset.card_pos.mpr ⟨a, haF⟩
    rw [hmode]
    by_cases hqF : q ∈ st.F
    · have : 2 ≤ st.F.card := two_le_card haF hqF haq
      simp [bonus, hdebt, hqF]
      first | omega | exact ⟨a, haF⟩
    · simp [bonus, hdebt, hqF]
      omega
  · -- the potential
    have hCcard : run.C.card = 2 := by rw [hC, Finset.card_pair hqs]
    have hWcard : run.W.card = S.k := run.vgood.2.2
    have hC'card : C'.card = S.k + 1 := by
      have h1 : (run.W.erase s).card = S.k - 1 := by
        rw [Finset.card_erase_of_mem hsW, hWcard]
      have h2 : a ∉ run.W.erase s := fun h => haW (Finset.mem_of_mem_erase h)
      have h3 : q ∉ insert a (run.W.erase s) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨haq.symm, fun h => hqW h.2⟩
      rw [hC', Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2, h1]
      have := S.hk
      omega
    have hbound : (1 : ℤ) + (if E.Nonempty then 1 else 0) + (if q ∈ st.F then 1 else 0) ≤
        st.F.card := by
      have h1 : 1 ≤ st.F.card := Finset.card_pos.mpr ⟨a, haF⟩
      split_ifs with hEn hqF hqF
      · obtain ⟨y, hy⟩ := hEn
        obtain ⟨hyF, hyH⟩ := Finset.mem_inter.mp hy
        have hya : y ≠ a := Finset.ne_of_mem_erase hyH
        have hyq : y ≠ q := fun h => hqH (h ▸ Finset.mem_of_mem_erase hyH)
        have := three_le_card haF hyF hqF (Ne.symm hya) haq hyq
        omega
      · obtain ⟨y, hy⟩ := hEn
        obtain ⟨hyF, hyH⟩ := Finset.mem_inter.mp hy
        have := two_le_card haF hyF (Ne.symm (Finset.ne_of_mem_erase hyH))
        omega
      · have := two_le_card haF hqF haq
        omega
      · omega
    rw [hmode]
    simp only [phi, hC'card, hCcard, hdebt, hdirty, decide_eq_true_eq]
    push_cast
    by_cases hqF : q ∈ st.F <;> by_cases hEn : E.Nonempty <;>
      simp only [hqF, hEn, if_true, if_false, not_true_eq_false, not_false_eq_true] at hbound ⊢ <;>
      split_ifs <;> linarith

end
end PagingWithDelay.NonclairvoyantLowerBound
