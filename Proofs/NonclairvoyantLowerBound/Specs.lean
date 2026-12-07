import Proofs.Analysis.Adaptive
import Proofs.DeadlineLowerBound.Charging

/-!
# Requests with a deadline, and what a nonclairvoyant algorithm sees

A `Spec` is a page, an arrival and a deadline; `Spec.toRequest` is free up to
the deadline. Appending later requests and moving a pending deadline from `1`
to the present leave the past unchanged for a nonclairvoyant algorithm
(`deadlineAgreeUpTo_of_specs`, `events_lt_eq`).
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset

noncomputable section

variable {Page : Type*}

/-- A request as the adversary describes it. -/
structure Spec (Page : Type*) where
  page : Page
  arrival : Time
  deadline : Time

/-- The request of a spec: free until the deadline, then delay at rate one. -/
def Spec.toRequest (spec : Spec Page) : Request Page where
  page := spec.page
  arrival := spec.arrival
  delay := fun wait => wait - (spec.deadline - spec.arrival)
  delay_continuous := continuous_id.sub continuous_const
  delay_mono := fun _ _ h => tsub_le_tsub_right h _
  delay_zero := zero_tsub _
  delay_unbounded := fun bound =>
    ⟨bound + (spec.deadline - spec.arrival), by simp⟩

theorem Spec.deadline_toRequest (spec : Spec Page) (h : spec.arrival ≤ spec.deadline) :
    spec.toRequest.deadline = spec.deadline := by
  have hset : {wait : Time | 0 < spec.toRequest.delay wait} =
      Set.Ioi (spec.deadline - spec.arrival) := by
    ext wait
    simp [Spec.toRequest, tsub_pos_iff_lt]
  show spec.arrival + sInf {wait : Time | 0 < spec.toRequest.delay wait} = spec.deadline
  rw [hset, csInf_Ioi]
  exact add_tsub_cancel_of_le h

/-- The fixed data of the construction: cache size, initial cache and universe. -/
structure Setup (Page : Type*) [DecidableEq Page] where
  k : ℕ
  hk : 1 ≤ k
  V : Finset Page
  hV : V.card = k + 4
  init : List Page
  init_nodup : init.Nodup
  init_length : init.length = k
  init_sub : ∀ page ∈ init, page ∈ V

variable [DecidableEq Page]

/-- The instance of a chronological list of specs. -/
def instanceOf (S : Setup Page) (specs : List (Spec Page))
    (chrono : specs.Pairwise fun first second => first.arrival ≤ second.arrival) :
    Instance Page where
  cacheSize := S.k
  initialCache := S.init
  requests := specs.map Spec.toRequest
  chronological := List.pairwise_map.mpr chrono
  positiveCapacity := S.hk
  initialCache_nodup := S.init_nodup
  initialCache_full := S.init_length

/-! ## Agreement before a change -/

omit [DecidableEq Page] in
theorem forall₂_filter {R : Request Page → Request Page → Prop} {p : Time → Bool} :
    ∀ {first second : List (Request Page)},
      List.Forall₂ (fun x y => x.arrival = y.arrival ∧ R x y) first second →
      List.Forall₂ R (first.filter fun x => p x.arrival) (second.filter fun x => p x.arrival)
  | [], [], _ => List.Forall₂.nil
  | x :: xs, y :: ys, List.Forall₂.cons hxy hrest => by
      have ih := forall₂_filter (p := p) hrest
      simp only [List.filter_cons, hxy.1]
      split
      · exact List.Forall₂.cons hxy.2 ih
      · exact ih

/-- Changing unreached deadlines and appending later specs is invisible at `s`. -/
theorem deadlineAgreeUpTo_of_specs (S : Setup Page) {old new : List (Spec Page)}
    {hold : old.Pairwise fun first second => first.arrival ≤ second.arrival}
    {hnew : new.Pairwise fun first second => first.arrival ≤ second.arrival}
    {s : Time} (f : Spec Page → Spec Page) (later : List (Spec Page))
    (hshape : new = old.map f ++ later)
    (hpage : ∀ r ∈ old, (f r).page = r.page)
    (harrival : ∀ r ∈ old, (f r).arrival = r.arrival)
    (hdeadline : ∀ r ∈ old, r.deadline ≤ s ∨ (f r).deadline ≤ s → (f r).deadline = r.deadline)
    (hwf : ∀ r ∈ old, r.arrival ≤ r.deadline ∧ r.arrival ≤ (f r).deadline)
    (hlater : ∀ r ∈ later, s < r.arrival) :
    (instanceOf S old hold).DeadlineAgreeUpTo (instanceOf S new hnew) s where
  cacheSize := rfl
  initialCache := rfl
  requests := by
    simp only [Instance.upTo, instanceOf, hshape, List.map_append, List.filter_append]
    have hnil : (later.map Spec.toRequest).filter (fun request => decide (request.arrival ≤ s)) = [] :=
      List.filter_eq_nil_iff.mpr fun request hrequest => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrequest
        simpa [Spec.toRequest] using hlater r hr
    rw [hnil, List.append_nil]
    apply forall₂_filter (p := fun a => decide (a ≤ s))
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun r hr => ⟨(harrival r hr).symm, ?_⟩
    refine ⟨(hpage r hr).symm, (harrival r hr).symm, fun hreach => ?_⟩
    have h1 := Spec.deadline_toRequest r (hwf r hr).1
    have h2 := Spec.deadline_toRequest (f r) (by rw [harrival r hr]; exact (hwf r hr).2)
    simp only [Function.comp] at hreach ⊢
    rw [h1, h2] at hreach ⊢
    exact (hdeadline r hr hreach).symm

/-! ## Equal traces before a change -/

/-- A nonclairvoyant algorithm acts identically before `t` on indistinguishable inputs. -/
theorem events_lt_eq {algorithm : DeadlineAlgorithm Page}
    (nonclairvoyant : algorithm.Nonclairvoyant) {first second : Instance Page} {t : Time}
    (h : ∀ s < t, first.DeadlineAgreeUpTo second s) :
    (algorithm first).events.filter (fun e => decide (e.time < t)) =
      (algorithm second).events.filter (fun e => decide (e.time < t)) :=
  Schedule.events_before_eq_of_prefix_eq _ _ t fun s hs =>
    nonclairvoyant.observationDetermined _ _ s (h s hs)

/-- The same up to and including `t`. -/
theorem events_le_eq {algorithm : DeadlineAlgorithm Page}
    (nonclairvoyant : algorithm.Nonclairvoyant) {first second : Instance Page} {t : Time}
    (h : first.DeadlineAgreeUpTo second t) :
    (algorithm first).events.filter (fun e => decide (e.time ≤ t)) =
      (algorithm second).events.filter (fun e => decide (e.time ≤ t)) :=
  congrArg Schedule.events (nonclairvoyant.observationDetermined _ _ t h)

/-! ## Chronological event lists -/

/-- The cache a list of events leaves. -/
def realCache (init : Finset Page) (events : List (FetchEvent Page)) : Finset Page :=
  events.foldl (fun _ e => e.cacheAfter) init

@[simp] theorem realCache_nil (init : Finset Page) : realCache init [] = init := rfl

theorem realCache_append (init : Finset Page) (first second : List (FetchEvent Page)) :
    realCache init (first ++ second) = realCache (realCache init first) second := by
  simp [realCache, List.foldl_append]

theorem cacheBefore_eq_realCache (schedule : Schedule Page) (t : Time) :
    schedule.cacheBefore t =
      realCache schedule.initialCache (schedule.events.filter fun e => decide (e.time < t)) := by
  simp [Schedule.cacheBefore, realCache, List.foldl_filter]

theorem validTransitions_append {init : Finset Page} {first second : List (FetchEvent Page)}
    (h : Schedule.ValidTransitionsFrom init (first ++ second)) :
    Schedule.ValidTransitionsFrom init first ∧
      Schedule.ValidTransitionsFrom (realCache init first) second := by
  induction first generalizing init with
  | nil => exact ⟨trivial, h⟩
  | cons e rest ih =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨ih1, ih2⟩ := ih h3
      exact ⟨⟨h1, h2, ih1⟩, by simpa [realCache] using ih2⟩

/-- In a chronological list, the events up to `t` form a prefix. -/
theorem filter_le_append_filter_gt {events : List (FetchEvent Page)}
    (chrono : events.Pairwise fun a b => a.time ≤ b.time) (t : Time) :
    events = events.filter (fun e => decide (e.time ≤ t)) ++
      events.filter (fun e => decide (t < e.time)) := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
      rw [List.pairwise_cons] at chrono
      by_cases he : e.time ≤ t
      · simp [he, not_lt.mpr he, ← ih chrono.2]
      · have hgt : t < e.time := lt_of_not_ge he
        have hall : ∀ x ∈ rest, t < x.time := fun x hx => hgt.trans_le (chrono.1 x hx)
        have h1 : rest.filter (fun e => decide (e.time ≤ t)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by simpa using hall x hx
        have h2 : rest.filter (fun e => decide (t < e.time)) = rest :=
          List.filter_eq_self.mpr fun x hx => by simpa using hall x hx
        simp [he, hgt, h1, h2]

/-- In a chronological list, events up to `t` are those before `t`, then at `t`. -/
theorem filter_le_eq_lt_append_eq {events : List (FetchEvent Page)}
    (chrono : events.Pairwise fun a b => a.time ≤ b.time) (t : Time) :
    events.filter (fun e => decide (e.time ≤ t)) =
      events.filter (fun e => decide (e.time < t)) ++
        events.filter (fun e => decide (e.time = t)) := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
      rw [List.pairwise_cons] at chrono
      rcases lt_trichotomy e.time t with hlt | heq | hgt
      · simp [hlt.le, hlt, hlt.ne, ih chrono.2]
      · have hall : ∀ x ∈ rest, t ≤ x.time := fun x hx => heq ▸ chrono.1 x hx
        have h1 : rest.filter (fun e => decide (e.time < t)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by simpa using hall x hx
        have h2 : rest.filter (fun e => decide (e.time ≤ t)) =
            rest.filter (fun e => decide (e.time = t)) :=
          List.filter_congr fun x hx => by
            simp only [decide_eq_decide]
            exact ⟨fun h => le_antisymm h (hall x hx), fun h => h.le⟩
        simp [heq, h1, h2]
      · have hall : ∀ x ∈ rest, t < x.time := fun x hx => hgt.trans_le (chrono.1 x hx)
        have h1 : ∀ (q : FetchEvent Page → Prop) [DecidablePred q],
            (∀ x, t < x.time → ¬ q x) → rest.filter (fun e => decide (q e)) = [] :=
          fun q _ hq => List.filter_eq_nil_iff.mpr fun x hx => by simpa using hq x (hall x hx)
        simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne',
          h1 (fun x => x.time ≤ t) (fun x hx => not_le.mpr hx),
          h1 (fun x => x.time < t) (fun x hx => not_lt.mpr hx.le),
          h1 (fun x => x.time = t) (fun x hx => hx.ne')]

theorem filter_lt_filter_le {events : List (FetchEvent Page)} {s t : Time} (h : s ≤ t) :
    (events.filter fun e => decide (e.time ≤ t)).filter (fun e => decide (e.time < s)) =
      events.filter fun e => decide (e.time < s) := by
  rw [List.filter_filter]
  exact List.filter_congr fun e _ => by
    by_cases h' : e.time < s
    · simp [h', h'.le.trans h]
    · simp [h']

theorem filter_lt_filter_lt {events : List (FetchEvent Page)} {s t : Time} (h : s ≤ t) :
    (events.filter fun e => decide (e.time < t)).filter (fun e => decide (e.time < s)) =
      events.filter fun e => decide (e.time < s) := by
  rw [List.filter_filter]
  exact List.filter_congr fun e _ => by
    by_cases h' : e.time < s
    · simp [h', h'.trans_le h]
    · simp [h']

/-! ## A deadline algorithm fetches at a forced deadline -/

/-- A missed page is fetched between arrival and deadline. -/
theorem exists_fetch_of_deadline {algorithm : DeadlineAlgorithm Page} {input : Instance Page}
    {spec : Spec Page} (hmem : spec.toRequest ∈ input.requests)
    (hmiss : spec.page ∉ (algorithm input).cacheBefore spec.arrival)
    (hle : spec.arrival ≤ spec.deadline) :
    ∃ e ∈ (algorithm input).events, e.fetched = spec.page ∧ spec.arrival ≤ e.time ∧
      e.time ≤ spec.deadline := by
  obtain ⟨e, he, hpage, harr, hservice⟩ :=
    Schedule.exists_fetch_of_miss (algorithm input) spec.toRequest
      ((algorithm.feasible input).eventuallyServed _ hmem) hmiss
  refine ⟨e, he, hpage, harr, ?_⟩
  have hzero := algorithm.meetsDeadlines input _ hmem
  rw [Schedule.requestCost, Schedule.serviceDelay, hservice, Option.getD_some] at hzero
  change e.time - spec.arrival - (spec.deadline - spec.arrival) = 0 at hzero
  rw [tsub_eq_zero_iff_le] at hzero
  have h' := add_le_add_right hzero spec.arrival
  change spec.arrival ≤ e.time at harr
  rwa [add_tsub_cancel_of_le harr, add_tsub_cancel_of_le hle] at h'

end
end PagingWithDelay.NonclairvoyantLowerBound
