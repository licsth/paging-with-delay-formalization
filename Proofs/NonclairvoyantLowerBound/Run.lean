import Proofs.NonclairvoyantLowerBound.Offline
import Proofs.NonclairvoyantLowerBound.Virtual
import Proofs.NonclairvoyantLowerBound.Shapes

/-!
# The adversary's state, and one round

A `Run` holds the input so far, the algorithm's trace up to `clock`, its virtual
cache `W`, the new holes `needy` still waiting for a request, and the
write-up's `H`, `𝒞`, `D_z`, `B` and mode. Unforced requests have deadline `1`.
A round happens at an instant `t` before the algorithm's next action: requests
arrive at the needy pages, at most one pending deadline is moved to `t`, and
the algorithm reacts. Being nonclairvoyant, it acts as before until `t`.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- Normal operation, or Step C; `debt`: the request at `q` is unserved, `dirty`: a promise was deleted. -/
inductive Mode (Page : Type*)
  | normal
  | stepC (a s q : Page) (debt dirty : Bool)

/-- Served by a schedule with holes `X` that served `T` in advance. -/
def Obl (X T : Finset Page) (r : Spec Page) : Prop :=
  r.deadline < 1 ∨ r.page ∉ X ∨ r.page ∈ T

/-- `{q}` while the old request at `q` is outstanding. -/
def qset (q : Page) (debt : Bool) : Finset Page := if debt then {q} else ∅

/-- A schedule for holes `X` having served `T` in advance, at cost `c`. -/
def WitN (S : Setup Page) (specs : List (Spec Page)) (clock : Time) (X T : Finset Page)
    (c : ℕ) : Prop :=
  Witness S.init.toFinset clock (fun r => r ∈ specs ∧ Obl X T r) (S.V \ X) c

/-- The invariant in normal operation (the write-up's Section 4). -/
structure InvN (S : Setup Page) (specs : List (Spec Page)) (clock : Time)
    (W needy H C : Finset Page) (D : Page → Shape Page) (B : ℕ) : Prop where
  H_sub : H ⊆ S.V
  H_card : H.card = 3
  C_sub : C ⊆ S.V \ H
  C_ne : C.Nonempty
  wf : ∀ z ∈ C, (D z).WF
  supp : ∀ z ∈ C, (D z).support ⊆ H
  clean : ∀ z ∈ C, Disjoint (D z).support (W ∪ needy)
  wit : ∀ z ∈ C, ∀ T, (T = ∅ ∨ (D z).Mem T) → WitN S specs clock (insert z H) T (B + T.card)

/-- The invariant inside Step C (the write-up's Table 1, with `H` replaced by `H'`). -/
structure InvC (S : Setup Page) (specs : List (Spec Page)) (clock : Time)
    (W needy H C : Finset Page) (D : Page → Shape Page) (B : ℕ)
    (a s q : Page) (debt dirty : Bool) : Prop where
  H_sub : H ⊆ S.V
  H_card : H.card = 3
  s_mem : s ∈ H
  a_mem : a ∈ S.V
  a_not : a ∉ H
  q_mem : q ∈ S.V
  q_not : q ∉ H
  a_ne_q : a ≠ q
  C_sub : C ⊆ S.V \ H
  q_C : q ∈ C
  wf : ∀ z ∈ C, (D z).WF
  supp : ∀ z ∈ C, (D z).support ⊆ H
  supp_q : (D q).support ⊆ H.erase s
  clean : ∀ z ∈ C, Disjoint ((D z).support.erase s) (W ∪ needy)
  tidy : dirty = false → (∀ z ∈ C, z ≠ q → z ≠ a → D z = .all H) ∧
    D q = .all (H.erase s) ∧ (a ∈ C → D a = .pin s H) ∧ Disjoint (H.erase s) W
  owed : debt = true → q ∉ W ∧ q ∉ needy
  upper : ∀ z ∈ C, ∀ T, (T = ∅ ∨ ((D z).Mem T ∧ s ∉ T)) →
    WitN S specs clock (insert z H) (T ∪ qset q debt) (B + T.card)
  lower : ∀ z ∈ C, z ≠ q → WitN S specs clock (insert q (insert z (H.erase s))) ∅ B

/-- The invariant of a mode. -/
def Inv (S : Setup Page) (specs : List (Spec Page)) (clock : Time)
    (W needy H C : Finset Page) (D : Page → Shape Page) (B : ℕ) : Mode Page → Prop
  | .normal => InvN S specs clock W needy H C D B
  | .stepC a s q debt dirty => InvC S specs clock W needy H C D B a s q debt dirty

open Classical in
/-- The potential: `(k+1-|𝒞|) + γ`, or `(k+1-|𝒞|) + [dirty] - [debt]` in Step C. -/
def phi (k : ℕ) (H C W : Finset Page) (D : Page → Shape Page) : Mode Page → ℤ
  | .normal => (k + 1 : ℤ) - C.card + (if Gamma H C W D then 1 else 0)
  | .stepC _ _ _ debt dirty =>
      (k + 1 : ℤ) - C.card + (if dirty then 1 else 0) - (if debt then 1 else 0)

/-- Advance payment for the one round without a forced deadline. -/
def bonus : Mode Page → ℕ
  | .stepC _ _ _ false _ => 1
  | _ => 0

/-- The state of the construction. -/
structure Run (alg : DeadlineAlgorithm Page) (S : Setup Page) where
  specs : List (Spec Page)
  chrono : specs.Pairwise fun first second => first.arrival ≤ second.arrival
  clock : Time
  clock_lt : clock < 1
  arrival_le : ∀ r ∈ specs, r.arrival ≤ clock
  deadline_cases : ∀ r ∈ specs, r.deadline = 1 ∨ (r.arrival ≤ r.deadline ∧ r.deadline ≤ clock)
  page_mem : ∀ r ∈ specs, r.page ∈ S.V
  past : List (FetchEvent Page)
  past_eq : (alg (instanceOf S specs chrono)).events.filter
    (fun e => decide (e.time ≤ clock)) = past
  W : Finset Page
  needy : Finset Page
  vgood : VGood S.V S.k (realCache S.init.toFinset past) W
  needy_sub : needy ⊆ S.V \ W
  pending : ∀ p ∈ S.V \ W, p ∉ needy → ∃ r ∈ specs, r.page = p ∧ r.deadline = 1 ∧
    p ∉ realCache S.init.toFinset (past.filter fun e => decide (e.time < r.arrival)) ∧
    ∀ e ∈ past, e.fetched = p → e.time < r.arrival
  H : Finset Page
  C : Finset Page
  D : Page → Shape Page
  B : ℕ
  mode : Mode Page
  inv : Inv S specs clock W needy H C D B mode
  rounds : ℕ
  rounds_le : rounds + bonus mode ≤ 2 * past.length
  potential : (S.k + 1 : ℤ) * B + phi S.k H C W D mode ≤
    past.length + ((S.k + 1) * (S.k + 1) + 1 : ℕ)

/-! ## The instant of the next round -/

/-- There is an instant after `clock`, before `1` and before every later event. -/
theorem exists_gap (events : List (FetchEvent Page)) {clock : Time} (h : clock < 1) :
    ∃ t, clock < t ∧ t < 1 ∧ ∀ e ∈ events, clock < e.time → t < e.time := by
  have : ∃ m, clock < m ∧ m ≤ 1 ∧ ∀ e ∈ events, clock < e.time → m ≤ e.time := by
    induction events with
    | nil => exact ⟨1, h, le_rfl, by simp⟩
    | cons e rest ih =>
        obtain ⟨m, hm, hm1, hrest⟩ := ih
        by_cases he : clock < e.time
        · refine ⟨min m e.time, lt_min hm he, (min_le_left _ _).trans hm1, ?_⟩
          rintro x (_ | ⟨_, hx⟩) hlt
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hrest x hx hlt)
        · refine ⟨m, hm, hm1, ?_⟩
          rintro x (_ | ⟨_, hx⟩) hlt
          · exact absurd hlt he
          · exact hrest x hx hlt
  obtain ⟨m, hm, hm1, hall⟩ := this
  obtain ⟨t, hct, htm⟩ := exists_between hm
  exact ⟨t, hct, htm.trans_le hm1, fun e he hlt => htm.trans_le (hall e he hlt)⟩

/-! ## One round -/

/-- What a round provides, whatever the step. -/
structure Step {alg : DeadlineAlgorithm Page} {S : Setup Page} (run : Run alg S)
    (pf : Option Page) where
  t : Time
  clock_lt_t : run.clock < t
  t_lt : t < 1
  specs : List (Spec Page)
  chrono : specs.Pairwise fun first second => first.arrival ≤ second.arrival
  arrival_le : ∀ r ∈ specs, r.arrival ≤ t
  deadline_cases : ∀ r ∈ specs, r.deadline = 1 ∨ (r.arrival ≤ r.deadline ∧ r.deadline ≤ t)
  page_mem : ∀ r ∈ specs, r.page ∈ S.V
  past : List (FetchEvent Page)
  past_eq : (alg (instanceOf S specs chrono)).events.filter
    (fun e => decide (e.time ≤ t)) = past
  W : Finset Page
  F : Finset Page
  vgood : VGood S.V S.k (realCache S.init.toFinset past) W
  W_sub : W ⊆ run.W ∪ F
  F_card : run.past.length + F.card ≤ past.length
  forced : ∀ p, pf = some p → p ∈ F
  pending : ∀ p ∈ S.V \ W, p ∉ (S.V \ W) ∩ (run.W ∪ F) → ∃ r ∈ specs, r.page = p ∧
    r.deadline = 1 ∧
    p ∉ realCache S.init.toFinset (past.filter fun e => decide (e.time < r.arrival)) ∧
    ∀ e ∈ past, e.fetched = p → e.time < r.arrival
  transport : ∀ (X T X' T' : Finset Page) (P : List Page) (c : ℕ) (z : Page),
    (∀ x ∈ S.V, (x ∉ X' ∨ x ∈ T') → x ∉ X ∨ x ∈ T ∨ x ∈ P) →
    (∀ p, pf = some p → p ∉ X ∨ (p ∈ T ∧ p ∉ run.needy) ∨ p ∈ P) →
    (∀ x ∈ run.needy, (x ∉ X' ∨ x ∈ T') → x ∉ X ∨ x ∈ P) →
    ValidMoves (S.V \ X) (chain t z P) →
    WitN S run.specs run.clock X T c →
    Witness S.init.toFinset t (fun r => r ∈ specs ∧ Obl X' T' r)
      (cacheAfter (S.V \ X) (chain t z P)) (c + P.length)

/-- **One round**, forcing the given page (if any). -/
theorem round_core {alg : DeadlineAlgorithm Page} (nonclairvoyant : alg.Nonclairvoyant)
    {S : Setup Page} (run : Run alg S) (pf : Option Page) (target : Option (Spec Page))
    (htarget : ∀ r, target = some r → r ∈ run.specs ∧ pf = some r.page ∧
      r.page ∉ run.needy ∧ r.deadline = 1 ∧
      r.page ∉ realCache S.init.toFinset (run.past.filter fun e => decide (e.time < r.arrival)) ∧
      ∀ e ∈ run.past, e.fetched = r.page → e.time < r.arrival)
    (hpf : ∀ p, pf = some p → p ∈ S.V \ run.W ∧
      (p ∈ run.needy ∨ ∃ r, target = some r ∧ r.page = p)) :
    Nonempty (Step run pf) := by
  classical
  set C0 := S.init.toFinset
  set I := instanceOf S run.specs run.chrono
  obtain ⟨t, hct, ht1, hgap⟩ := exists_gap (alg I).events run.clock_lt
  -- the new input
  set f : Spec Page → Spec Page := fun r =>
    if target = some r then ⟨r.page, r.arrival, t⟩ else r with hf
  set news : List (Spec Page) := run.needy.toList.map
    fun x => ⟨x, t, if pf = some x then t else 1⟩ with hnews
  set specs' := run.specs.map f ++ news with hspecs'
  have hf_page : ∀ r, (f r).page = r.page := fun r => by
    simp only [hf]; split <;> rfl
  have hf_arr : ∀ r, (f r).arrival = r.arrival := fun r => by
    simp only [hf]; split <;> rfl
  have hnews_mem : ∀ r ∈ news, r.page ∈ run.needy ∧ r.arrival = t ∧
      r.deadline = (if pf = some r.page then t else 1) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨Finset.mem_toList.mp hx, rfl, rfl⟩
  have hold_arr : ∀ r ∈ run.specs, r.arrival < t :=
    fun r hr => (run.arrival_le r hr).trans_lt hct
  have chrono' : specs'.Pairwise fun first second => first.arrival ≤ second.arrival := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (run.chrono.imp fun {a b} h => by rwa [hf_arr, hf_arr])
    · exact List.Pairwise.imp_of_mem (fun ha hb _ => by
          rw [(hnews_mem _ ha).2.1, (hnews_mem _ hb).2.1])
        (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    · intro a ha b hb
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      rw [hf_arr, (hnews_mem b hb).2.1]
      exact (hold_arr a₀ ha₀).le
  set I' := instanceOf S specs' chrono'
  -- the algorithm acts identically before `t`
  have hagree : ∀ s < t, I.DeadlineAgreeUpTo I' s := by
    intro s hs
    refine deadlineAgreeUpTo_of_specs S f news rfl (fun r _ => hf_page r) (fun r _ => hf_arr r)
      ?_ ?_ ?_
    · intro r hr hreach
      by_cases ht : target = some r
      · obtain ⟨-, -, -, h1, -⟩ := htarget r ht
        exfalso
        simp only [hf, if_pos ht] at hreach
        rcases hreach with h | h
        · rw [h1] at h
          exact absurd (h.trans_lt (hs.trans ht1)) (lt_irrefl _)
        · exact absurd (h.trans_lt hs) (lt_irrefl _)
      · simp only [hf, if_neg ht]
    · intro r hr
      refine ⟨?_, ?_⟩
      · rcases run.deadline_cases r hr with h | h
        · rw [h]; exact (run.arrival_le r hr).trans run.clock_lt.le
        · exact h.1
      · simp only [hf]
        split
        · exact (hold_arr r hr).le
        · rcases run.deadline_cases r hr with h | h
          · rw [h]; exact (run.arrival_le r hr).trans run.clock_lt.le
          · exact h.1
    · intro r hr
      rw [(hnews_mem r hr).2.1]
      exact hs
  have hlt : (alg I').events.filter (fun e => decide (e.time < t)) = run.past := by
    rw [← events_lt_eq nonclairvoyant hagree, ← run.past_eq]
    exact List.filter_congr fun e he => by
      simp only [decide_eq_decide]
      constructor
      · intro h
        by_contra hgt
        exact (hgap e he (lt_of_not_ge hgt)).not_gt h
      · intro h
        exact h.trans_lt hct
  -- the reaction at `t`
  have hfeas := alg.feasible I'
  have hinit : (alg I').initialCache = C0 := hfeas.initialCache
  set E := (alg I').events.filter fun e => decide (e.time = t)
  set past' := (alg I').events.filter fun e => decide (e.time ≤ t) with hpast'
  have hpast'_eq : past' = run.past ++ E := by
    rw [hpast', filter_le_eq_lt_append_eq hfeas.chronological, hlt]
  have hvalidAll := hfeas.validTransitions
  rw [hinit, filter_le_append_filter_gt hfeas.chronological t, ← hpast', hpast'_eq,
    List.append_assoc] at hvalidAll
  have hvalidE : Schedule.ValidTransitionsFrom (realCache C0 run.past) E :=
    (validTransitions_append (validTransitions_append hvalidAll).2).1
  have hcapE : ∀ e ∈ E, e.cacheAfter.card ≤ S.k := fun e he =>
    hfeas.capacity e (List.mem_of_mem_filter he)
  set st1 := vrun S.V ⟨realCache C0 run.past, run.W, ∅⟩ E
  obtain ⟨v1, v2, v3, -, v5, v6⟩ := vrun_spec (V := S.V) (k := S.k) E
    ⟨realCache C0 run.past, run.W, ∅⟩ run.vgood hvalidE hcapE
  have hreal : st1.real = realCache C0 past' := by
    rw [v2, hpast'_eq, realCache_append]
  have hE_time : ∀ e ∈ E, e.time = t := fun e he => by
    simpa using (List.mem_filter.mp he).2
  -- old events are early
  have hpast_early : ∀ e ∈ run.past, e.time ≤ run.clock := fun e he => by
    rw [← run.past_eq] at he
    simpa using (List.mem_filter.mp he).2
  have hfilter_old : ∀ a ≤ t, past'.filter (fun e => decide (e.time < a)) =
      run.past.filter (fun e => decide (e.time < a)) := by
    intro a ha
    rw [hpast'_eq, List.filter_append]
    have : E.filter (fun e => decide (e.time < a)) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by simpa [hE_time e he] using ha
    rw [this, List.append_nil]
  have hcacheBefore : ∀ a ≤ t, (alg I').cacheBefore a =
      realCache C0 (run.past.filter fun e => decide (e.time < a)) := by
    intro a ha
    rw [cacheBefore_eq_realCache, hinit, ← filter_lt_filter_lt ha, hlt]
  have hpast_lt_t : run.past.filter (fun e => decide (e.time < t)) = run.past :=
    List.filter_eq_self.mpr fun e he => by simpa using (hpast_early e he).trans_lt hct
  have hW_hole : ∀ p ∈ S.V \ run.W, p ∉ realCache C0 run.past := fun p hp hreal => by
    rw [Finset.mem_sdiff] at hp
    exact hp.2 (run.vgood.1 (Finset.mem_inter.mpr ⟨hreal, hp.1⟩))
  -- the forced page is fetched at `t`
  have hforced : ∀ p, pf = some p → p ∈ st1.F := by
    intro p hp
    obtain ⟨hpV, hcase⟩ := hpf p hp
    obtain ⟨r, hr, hpage, harr, hdl, hmiss, hearly⟩ :
        ∃ r ∈ specs', r.page = p ∧ r.arrival ≤ t ∧ r.deadline = t ∧
          p ∉ realCache C0 (run.past.filter fun e => decide (e.time < r.arrival)) ∧
          ∀ e ∈ run.past, e.fetched = p → e.time < r.arrival := by
      rcases hcase with hneedy | ⟨r₀, ht0, hr₀p⟩
      · refine ⟨⟨p, t, t⟩, List.mem_append_right _ (List.mem_map.mpr
          ⟨p, Finset.mem_toList.mpr hneedy, by simp [hp]⟩), rfl, le_rfl, rfl, ?_, ?_⟩
        · rw [hpast_lt_t]
          exact hW_hole p hpV
        · exact fun e he _ => (hpast_early e he).trans_lt hct
      · obtain ⟨hr₀, -, -, -, hmiss₀, hearly₀⟩ := htarget r₀ ht0
        refine ⟨f r₀, List.mem_append_left _ (List.mem_map_of_mem hr₀), by rw [hf_page, hr₀p],
          by rw [hf_arr]; exact (hold_arr r₀ hr₀).le, by simp [hf, ht0], ?_, ?_⟩
        · rw [hf_arr, ← hr₀p]; exact hmiss₀
        · rw [hf_arr, ← hr₀p]; exact hearly₀
    have hmem : r.toRequest ∈ I'.requests := List.mem_map_of_mem hr
    have hmiss' : r.page ∉ (alg I').cacheBefore r.arrival := by
      rw [hcacheBefore r.arrival harr, hpage]
      exact hmiss
    obtain ⟨e, he, hfe, hae, het⟩ := exists_fetch_of_deadline hmem hmiss' (hdl ▸ harr)
    have heq : e.time = t := by
      rw [hdl] at het
      by_contra hne
      have hlt' : e.time < t := lt_of_le_of_ne het hne
      have hein : e ∈ run.past := by
        rw [← hlt]
        exact List.mem_filter.mpr ⟨he, by simpa using hlt'⟩
      exact (hearly e hein (hfe.trans hpage)).not_ge hae
    exact v6 p (Finset.mem_sdiff.mp hpV).1 (Finset.mem_sdiff.mp hpV).2
      ⟨e, List.mem_filter.mpr ⟨he, by simpa using heq⟩, hfe.trans hpage⟩
  refine ⟨{
    t := t
    clock_lt_t := hct
    t_lt := ht1
    specs := specs'
    chrono := chrono'
    arrival_le := ?_
    deadline_cases := ?_
    page_mem := ?_
    past := past'
    past_eq := rfl
    W := st1.W
    F := st1.F
    vgood := hreal ▸ v1
    W_sub := by simpa using v3
    F_card := ?_
    forced := ?_
    pending := ?_
    transport := ?_ }⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      rw [hf_arr]
      exact (hold_arr r₀ hr₀).le
    · exact (hnews_mem r hr).2.1.le
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      simp only [hf]
      split
      · exact Or.inr ⟨(hold_arr r₀ hr₀).le, le_rfl⟩
      · rcases run.deadline_cases r₀ hr₀ with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, h.2.trans hct.le⟩
    · obtain ⟨-, harr, hdl⟩ := hnews_mem r hr
      rw [hdl]
      split
      · exact Or.inr ⟨harr.le, le_rfl⟩
      · exact Or.inl rfl
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      rw [hf_page]
      exact run.page_mem r₀ hr₀
    · exact (Finset.mem_sdiff.mp (run.needy_sub (hnews_mem r hr).1)).1
  · have hlen : past'.length = run.past.length + E.length := by
      rw [hpast'_eq, List.length_append]
    have v5' : st1.F.card ≤ E.length := by
      have := v5
      simp only [Finset.card_empty, zero_add] at this
      exact this
    omega
  · exact hforced
  · -- pending requests of the new holes
    intro p hp hnot
    have hpV := (Finset.mem_sdiff.mp hp).1
    have hpW : p ∉ run.W := fun h => hnot (Finset.mem_inter.mpr ⟨hp, Finset.mem_union_left _ h⟩)
    have hpF : p ∉ st1.F := fun h => hnot (Finset.mem_inter.mpr ⟨hp, Finset.mem_union_right _ h⟩)
    have hnoE : ∀ e ∈ E, e.fetched ≠ p := fun e he hfe =>
      hpF (v6 p hpV hpW ⟨e, he, hfe⟩)
    have hpf_ne : pf ≠ some p := fun h => hpF (hforced p h)
    by_cases hneedy : p ∈ run.needy
    · refine ⟨⟨p, t, 1⟩, List.mem_append_right _ (List.mem_map.mpr
        ⟨p, Finset.mem_toList.mpr hneedy, by simp [hpf_ne]⟩), rfl, rfl, ?_, ?_⟩
      · rw [hfilter_old t le_rfl, hpast_lt_t]
        exact hW_hole p (Finset.mem_sdiff.mpr ⟨hpV, hpW⟩)
      · intro e he hfe
        rw [hpast'_eq] at he
        rcases List.mem_append.mp he with he | he
        · exact (hpast_early e he).trans_lt hct
        · exact absurd hfe (hnoE e he)
    · obtain ⟨r, hr, hpage, hdl, hmiss, hearly⟩ :=
        run.pending p (Finset.mem_sdiff.mpr ⟨hpV, hpW⟩) hneedy
      have hnt : target ≠ some r := fun h => hpf_ne (hpage ▸ (htarget r h).2.1)
      refine ⟨r, List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, by simp [hf, hnt]⟩),
        hpage, hdl, ?_, ?_⟩
      · rw [hfilter_old r.arrival (hold_arr r hr).le]
        exact hmiss
      · intro e he hfe
        rw [hpast'_eq] at he
        rcases List.mem_append.mp he with he | he
        · exact hearly e he hfe
        · exact absurd hfe (hnoE e he)
  · -- transport of witnesses
    intro X T X' T' P c z h1 h2 h3 hvalid w
    rw [← length_chain t P z]
    refine w.extend hct.le _ hvalid (time_chain t P z) fun r hrO => ?_
    obtain ⟨hr, hobl⟩ := hrO
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      refine ⟨by rw [hf_arr]; exact (hold_arr r₀ hr₀).le, ?_⟩
      by_cases ht : target = some r₀
      · obtain ⟨-, hpf₀, hneedy₀, hdl₀, -⟩ := htarget r₀ ht
        have hfr : f r₀ = ⟨r₀.page, r₀.arrival, t⟩ := by simp [hf, ht]
        rw [hfr]
        rcases h2 r₀.page hpf₀ with h | ⟨h, -⟩ | h
        · exact Or.inr (Or.inr ⟨r₀, ⟨hr₀, Or.inr (Or.inl h)⟩, rfl, rfl, Or.inr hct.le⟩)
        · exact Or.inr (Or.inr ⟨r₀, ⟨hr₀, Or.inr (Or.inr h)⟩, rfl, rfl, Or.inr hct.le⟩)
        · exact Or.inl ⟨fetched_chain t P z _ h, le_rfl⟩
      · have hfr : f r₀ = r₀ := by simp [hf, ht]
        rw [hfr] at hobl ⊢
        rcases run.deadline_cases r₀ hr₀ with hdl | hdl
        · rcases hobl with hobl | hobl
          · rw [hdl] at hobl; exact absurd hobl (lt_irrefl _)
          rcases h1 r₀.page (run.page_mem r₀ hr₀) hobl with h | h | h
          · exact Or.inr (Or.inr ⟨r₀, ⟨hr₀, Or.inr (Or.inl h)⟩, rfl, rfl, Or.inl le_rfl⟩)
          · exact Or.inr (Or.inr ⟨r₀, ⟨hr₀, Or.inr (Or.inr h)⟩, rfl, rfl, Or.inl le_rfl⟩)
          · exact Or.inl ⟨fetched_chain t P z _ h, hdl ▸ ht1.le⟩
        · exact Or.inr (Or.inr ⟨r₀, ⟨hr₀, Or.inl (hdl.2.trans_lt run.clock_lt)⟩, rfl, rfl,
            Or.inl le_rfl⟩)
    · obtain ⟨hneedy, harr, hdl⟩ := hnews_mem r hr
      have hrV : r.page ∈ S.V := (Finset.mem_sdiff.mp (run.needy_sub hneedy)).1
      refine ⟨harr.le, ?_⟩
      by_cases hpr : pf = some r.page
      · rw [if_pos hpr] at hdl
        rcases h2 r.page hpr with h | ⟨-, h⟩ | h
        · exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hrV, h⟩, harr ▸ hct⟩)
        · exact absurd hneedy h
        · exact Or.inl ⟨fetched_chain t P z _ h, hdl ▸ le_rfl⟩
      · rw [if_neg hpr] at hdl
        have hobl' : r.page ∉ X' ∨ r.page ∈ T' := by
          rcases hobl with h | h
          · rw [hdl] at h; exact absurd h (lt_irrefl _)
          · exact h
        rcases h3 r.page hneedy hobl' with h | h
        · exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hrV, h⟩, harr ▸ hct⟩)
        · exact Or.inl ⟨fetched_chain t P z _ h, hdl ▸ ht1.le⟩

end
end PagingWithDelay.NonclairvoyantLowerBound
