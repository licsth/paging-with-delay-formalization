import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic

/-!
# The collections `D_z` and the indicator `γ`

The write-up's collections `D_z` (its equation `eq:shapes`) are all nonempty
subsets of `L`, or all subsets of `L` containing `a`. `eraseSet P` deletes every
set meeting `P`, and `Gamma` is `γ` for `h = 4`.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset

variable {Page : Type*} [DecidableEq Page]

/-- A collection of advance-service sets. -/
inductive Shape (Page : Type*)
  /-- All nonempty subsets of `L`. -/
  | all (L : Finset Page)
  /-- All subsets of `L` that contain `a`. -/
  | pin (a : Page) (L : Finset Page)

namespace Shape

/-- Membership in the collection. -/
def Mem : Shape Page → Finset Page → Prop
  | all L, S => S.Nonempty ∧ S ⊆ L
  | pin a L, S => a ∈ S ∧ S ⊆ L

/-- The pages the sets of the collection are drawn from. -/
def support : Shape Page → Finset Page
  | all L => L
  | pin _ L => L

/-- The pinned page belongs to the set it is pinned in. -/
def WF : Shape Page → Prop
  | all _ => True
  | pin a L => a ∈ L

/-- Delete every set that meets `P`. -/
def eraseSet (P : Finset Page) : Shape Page → Shape Page
  | all L => all (L \ P)
  | pin a L => if a ∈ P then all ∅ else pin a (L \ P)

/-- The collection is empty. -/
def IsEmpty : Shape Page → Prop
  | all L => L = ∅
  | pin _ _ => False

/-- The collection is `{{x}}`. -/
def IsSingle (x : Page) : Shape Page → Prop
  | all L => L = {x}
  | pin a L => a = x ∧ L = {x}

omit [DecidableEq Page] in
theorem Mem.subset_support {D : Shape Page} {S : Finset Page} (h : D.Mem S) :
    S ⊆ D.support := by
  cases D with
  | all L => exact h.2
  | pin a L => exact h.2

omit [DecidableEq Page] in
theorem Mem.nonempty {D : Shape Page} {S : Finset Page} (h : D.Mem S) : S.Nonempty := by
  cases D with
  | all L => exact h.1
  | pin a L => exact ⟨a, h.1⟩

theorem mem_eraseSet {P : Finset Page} {D : Shape Page} {S : Finset Page} :
    (D.eraseSet P).Mem S ↔ D.Mem S ∧ Disjoint S P := by
  cases D with
  | all L =>
      simp only [eraseSet, Mem, Finset.subset_sdiff]
      tauto
  | pin a L =>
      by_cases ha : a ∈ P
      · simp only [eraseSet, if_pos ha, Mem, Finset.subset_empty]
        constructor
        · rintro ⟨hne, rfl⟩
          simp at hne
        · rintro ⟨⟨haS, _⟩, hdisj⟩
          exact absurd ha (Finset.disjoint_left.mp hdisj haS)
      · simp only [eraseSet, if_neg ha, Mem, Finset.subset_sdiff]
        tauto

theorem support_eraseSet (P : Finset Page) (D : Shape Page) :
    (D.eraseSet P).support ⊆ D.support \ P := by
  cases D with
  | all L => exact Finset.Subset.refl _
  | pin a L =>
      by_cases ha : a ∈ P
      · simp [eraseSet, ha, support]
      · simp [eraseSet, ha, support]

theorem WF.eraseSet {D : Shape Page} (h : D.WF) (P : Finset Page) : (D.eraseSet P).WF := by
  cases D with
  | all L => trivial
  | pin a L =>
      by_cases ha : a ∈ P
      · simp [Shape.eraseSet, ha, WF]
      · simpa [Shape.eraseSet, ha, WF] using And.intro h ha

@[simp] theorem eraseSet_empty (D : Shape Page) : D.eraseSet ∅ = D := by
  cases D with
  | all L => simp [Shape.eraseSet]
  | pin a L => simp [Shape.eraseSet]

omit [DecidableEq Page] in
theorem mem_singleton_all {L : Finset Page} {x : Page} : (all L).Mem {x} ↔ x ∈ L := by
  simp [Mem]

omit [DecidableEq Page] in
theorem mem_singleton_pin {a : Page} {L : Finset Page} {x : Page} :
    (pin a L).Mem {x} ↔ a = x ∧ x ∈ L := by
  simp [Mem]

omit [DecidableEq Page] in
theorem IsSingle.support {D : Shape Page} {x : Page} (h : D.IsSingle x) : D.support = {x} := by
  cases D with
  | all L => exact h
  | pin a L => exact h.2

omit [DecidableEq Page] in
theorem IsEmpty.support {D : Shape Page} (h : D.IsEmpty) : D.support = ∅ := by
  cases D with
  | all L => exact h
  | pin a L => exact h.elim

omit [DecidableEq Page] in
theorem not_isSingle_of_card {D : Shape Page} {x : Page} (h : 2 ≤ D.support.card) :
    ¬ D.IsSingle x := fun hs => by
  rw [hs.support] at h
  simp at h

omit [DecidableEq Page] in
theorem not_isEmpty_of_nonempty {D : Shape Page} (h : D.support.Nonempty) : ¬ D.IsEmpty :=
  fun he => by
    rw [he.support] at h
    simp at h

/-- A well-formed collection with no singleton is empty. -/
theorem isEmpty_of_forall {D : Shape Page} (hwf : D.WF) (h : ∀ x, ¬ D.Mem {x}) : D.IsEmpty := by
  cases D with
  | all L =>
      show L = ∅
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact h x (mem_singleton_all.mpr hx)
  | pin a L => exact h a (mem_singleton_pin.mpr ⟨rfl, hwf⟩)

/-- The write-up's `D^{(a)}`: with `{a} ∈ D`, adding `a` to a nonempty set gives a member. -/
theorem mem_insert_of_mem_singleton {D : Shape Page} {a : Page} (ha : D.Mem {a})
    {S : Finset Page} (hS : (all (D.support.erase a)).Mem S) : D.Mem (insert a S) := by
  obtain ⟨hne, hsub⟩ := hS
  have hsub' : insert a S ⊆ D.support := Finset.insert_subset
    (ha.subset_support (Finset.mem_singleton_self a))
    (hsub.trans (Finset.erase_subset _ _))
  cases D with
  | all L => exact ⟨Finset.insert_nonempty _ _, hsub'⟩
  | pin b L =>
      obtain ⟨hb, -⟩ := mem_singleton_pin.mp ha
      exact ⟨hb ▸ Finset.mem_insert_self _ _, hsub'⟩

omit [DecidableEq Page] in
theorem IsSingle.mem {D : Shape Page} {x : Page} (h : D.IsSingle x) : D.Mem {x} := by
  cases D with
  | all L => exact mem_singleton_all.mpr (h ▸ Finset.mem_singleton_self x)
  | pin a L => exact mem_singleton_pin.mpr ⟨h.1, h.2 ▸ Finset.mem_singleton_self x⟩

/-- If `{a} ∈ D` and nothing else is left, `D = {{a}}`. -/
theorem isSingle_of_erase {D : Shape Page} {a : Page} (ha : D.Mem {a})
    (h : D.support.erase a = ∅) : D.IsSingle a := by
  have hmem : a ∈ D.support := ha.subset_support (Finset.mem_singleton_self a)
  have hsupp : D.support = {a} := by
    rw [← Finset.insert_erase hmem, h]
    rfl
  cases D with
  | all L => exact hsupp
  | pin b L => exact ⟨(mem_singleton_pin.mp ha).1, hsupp⟩

end Shape

open Classical in
/-- The indicator `γ` of the potential for `h = 4`. -/
def Gamma (H C W : Finset Page) (D : Page → Shape Page) : Prop :=
  (H ∩ W).Nonempty ∨ (∃ z ∈ C, (D z).IsEmpty) ∨
    (∃ s ∈ C, ∃ x, (D s).IsSingle x ∧ ∃ z ∈ C, z ≠ s ∧ ¬ (D z).Mem {x}) ∨
    (∃ s x, C = {s} ∧ (D s).IsSingle x)

/-- `γ` can only drop when the algorithm holds fewer pages of `H`. -/
theorem Gamma.mono_W {H C W W' : Finset Page} {D : Page → Shape Page}
    (h : Gamma H C W' D) (hW : H ∩ W' ⊆ H ∩ W) : Gamma H C W D := by
  rcases h with h | h
  · exact Or.inl (h.mono hW)
  · exact Or.inr h

/-- **Removing `p` from `𝒞` raises `γ` only in the situation of Step C.** -/
theorem Gamma.of_erase {H C W : Finset Page} {D : Page → Shape Page} {p : Page}
    (h : Gamma H (C.erase p) W D) :
    Gamma H C W D ∨ ∃ s x, C = {p, s} ∧ p ≠ s ∧ (D s).IsSingle x ∧ (D p).Mem {x} ∧
      H ∩ W = ∅ := by
  by_cases hG : Gamma H C W D
  · exact Or.inl hG
  right
  have hHW : H ∩ W = ∅ := by
    by_contra hne
    exact hG (Or.inl (Finset.nonempty_iff_ne_empty.mpr hne))
  rcases h with h | ⟨z, hz, he⟩ | ⟨s, hs, x, hsx, z, hz, hzs, hnot⟩ | ⟨s, x, hC, hsx⟩
  · exact absurd (Or.inl h) hG
  · exact absurd (Or.inr (Or.inl ⟨z, Finset.mem_of_mem_erase hz, he⟩)) hG
  · exact absurd (Or.inr (Or.inr (Or.inl ⟨s, Finset.mem_of_mem_erase hs, x, hsx, z,
      Finset.mem_of_mem_erase hz, hzs, hnot⟩))) hG
  · have hsC : s ∈ C := Finset.mem_of_mem_erase (hC ▸ Finset.mem_singleton_self s)
    have hps : p ≠ s := fun hps => by
      have := hC ▸ Finset.mem_singleton_self s
      exact (Finset.mem_erase.mp this).1 hps.symm
    by_cases hp : p ∈ C
    · have hCeq : C = {p, s} := by
        rw [← Finset.insert_erase hp, hC]
      refine ⟨s, x, hCeq, hps, hsx, ?_, hHW⟩
      by_contra hnot
      exact hG (Or.inr (Or.inr (Or.inl ⟨s, hsC, x, hsx, p, hp, hps, hnot⟩)))
    · rw [Finset.erase_eq_of_notMem hp] at hC
      exact absurd (Or.inr (Or.inr (Or.inr ⟨s, x, hC, hsx⟩))) hG

end PagingWithDelay.NonclairvoyantLowerBound
