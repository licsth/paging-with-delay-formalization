import Proofs.NonclairvoyantLowerBound.Specs
import Proofs.DeadlineLowerBound.Bridge

/-!
# Offline schedules that pass through pages

Offline schedules are move lists as in the `k+1/2` lower bound, except that
several moves may share an instant: a schedule *passes through* a page by
fetching and evicting it at once (`chain`). `Witness` is what the adversary
asserts about such a schedule, and `exists_schedule_of_moves` turns a move list
into a feasible `Schedule` meeting every deadline.
-/

namespace PagingWithDelay.NonclairvoyantLowerBound

open Finset DeadlineLowerBound

noncomputable section

variable {Page : Type*} [DecidableEq Page]

/-- The page is cached at arrival, or fetched between arrival and deadline. -/
def Serves (start : Finset Page) (moves : List (Move Page)) (r : Spec Page) : Prop :=
  r.page ∈ DeadlineLowerBound.cacheBefore start moves r.arrival ∨
    ∃ mv ∈ moves, mv.fetched = r.page ∧ r.arrival ≤ mv.time ∧ mv.time ≤ r.deadline

/-- A schedule up to `now` with at most `cost` moves, ending in `K`, serving `O`. -/
def Witness (start : Finset Page) (now : Time) (O : Spec Page → Prop) (K : Finset Page)
    (cost : ℕ) : Prop :=
  ∃ moves : List (Move Page), ValidMoves start moves ∧
    moves.Pairwise (fun a b => a.time ≤ b.time) ∧ (∀ mv ∈ moves, mv.time ≤ now) ∧
    moves.length ≤ cost ∧ cacheAfter start moves = K ∧ ∀ r, O r → Serves start moves r

theorem Witness.mono {start : Finset Page} {now : Time} {O O' : Spec Page → Prop}
    {K : Finset Page} {c c' : ℕ} (w : Witness start now O K c) (hO : ∀ r, O' r → O r)
    (hc : c ≤ c') : Witness start now O' K c' := by
  obtain ⟨moves, h1, h2, h3, h4, h5, h6⟩ := w
  exact ⟨moves, h1, h2, h3, h4.trans hc, h5, fun r hr => h6 r (hO r hr)⟩

theorem Witness.congr_cache {start : Finset Page} {now : Time} {O : Spec Page → Prop}
    {K K' : Finset Page} {c : ℕ} (w : Witness start now O K c) (h : K = K') :
    Witness start now O K' c := h ▸ w

/-! ## Passing through a list of pages -/

/-- Pass through the pages at time `t`, the first fetch evicting `prev`. -/
def chain (t : Time) : Page → List Page → List (Move Page)
  | _, [] => []
  | prev, p :: rest => ⟨t, p, prev⟩ :: chain t p rest

theorem chain_spec (t : Time) (Base : Finset Page) :
    ∀ (P : List Page) (prev : Page), prev ∉ Base → (∀ p ∈ P, p ∉ Base) → (prev :: P).Nodup →
      ValidMoves (insert prev Base) (chain t prev P) ∧
        cacheAfter (insert prev Base) (chain t prev P) =
          insert ((prev :: P).getLast (List.cons_ne_nil _ _)) Base := by
  intro P
  induction P with
  | nil => intro prev _ _ _; exact ⟨trivial, rfl⟩
  | cons p rest ih =>
      intro prev hprev hP hnodup
      have hp : p ∉ Base := hP p List.mem_cons_self
      have hne : p ≠ prev := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
      have happly : applyMove (insert prev Base) ⟨t, p, prev⟩ = insert p Base := by
        simp [applyMove, Finset.erase_insert hprev]
      obtain ⟨hvalid, hcache⟩ := ih p hp (fun x hx => hP x (List.mem_cons_of_mem _ hx))
        (List.nodup_cons.mp hnodup).2
      refine ⟨⟨Finset.mem_insert_self _ _, ?_, happly ▸ hvalid⟩, ?_⟩
      · simp [hne, hp]
      · simp only [chain, cacheAfter, List.foldl_cons] at hcache ⊢
        rw [happly, List.getLast_cons (List.cons_ne_nil _ _)]
        exact hcache

omit [DecidableEq Page] in
theorem length_chain (t : Time) : ∀ (P : List Page) (prev : Page),
    (chain t prev P).length = P.length
  | [], _ => rfl
  | _ :: rest, _ => by simp [chain, length_chain t rest]

omit [DecidableEq Page] in
theorem time_chain (t : Time) : ∀ (P : List Page) (prev : Page),
    ∀ mv ∈ chain t prev P, mv.time = t
  | [], _ => by simp [chain]
  | p :: rest, prev => by
      intro mv hmv
      rcases List.mem_cons.mp hmv with rfl | hmv
      · rfl
      · exact time_chain t rest p mv hmv

omit [DecidableEq Page] in
theorem fetched_chain (t : Time) : ∀ (P : List Page) (prev : Page),
    ∀ p ∈ P, ∃ mv ∈ chain t prev P, mv.fetched = p
  | [], _ => by simp
  | x :: rest, prev => by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨mv, hmv, hf⟩ := fetched_chain t rest x p hp
        exact ⟨mv, List.mem_cons_of_mem _ hmv, hf⟩

/-- Passing through `T` and keeping `x` replaces `z` by `x`. -/
theorem cacheAfter_chain {K : Finset Page} {z x : Page} {T : List Page} (t : Time)
    (hz : z ∈ K) (hT : ∀ p ∈ T, p ∉ K) (hx : x ∉ K) (hnodup : (T ++ [x]).Nodup) :
    ValidMoves K (chain t z (T ++ [x])) ∧
      cacheAfter K (chain t z (T ++ [x])) = insert x (K.erase z) := by
  have hK : K = insert z (K.erase z) := (Finset.insert_erase hz).symm
  have hP : ∀ p ∈ T ++ [x], p ∉ K.erase z := by
    intro p hp hmem
    rcases List.mem_append.mp hp with hp | hp
    · exact hT p hp (Finset.mem_of_mem_erase hmem)
    · rw [List.mem_singleton.mp hp] at hmem
      exact hx (Finset.mem_of_mem_erase hmem)
  have hzP : z ∉ T ++ [x] := by
    intro hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hT z hmem hz
    · exact hx (List.mem_singleton.mp hmem ▸ hz)
  obtain ⟨hvalid, hcache⟩ := chain_spec t (K.erase z) (T ++ [x]) z
    (Finset.notMem_erase z K) hP (List.nodup_cons.mpr ⟨hzP, hnodup⟩)
  rw [← hK] at hvalid hcache
  refine ⟨hvalid, hcache.trans ?_⟩
  congr 1
  simp

/-! ## Changing a witness -/

theorem cacheBefore_append_late {start : Finset Page} {moves extra : List (Move Page)}
    {s : Time} (hlate : ∀ mv ∈ extra, s ≤ mv.time) :
    DeadlineLowerBound.cacheBefore start (moves ++ extra) s =
      DeadlineLowerBound.cacheBefore start moves s := by
  have hfilter : extra.filter (fun mv => decide (mv.time < s)) = [] :=
    List.filter_eq_nil_iff.mpr fun mv hmv => by simpa using hlate mv hmv
  rw [DeadlineLowerBound.cacheBefore, List.filter_append, hfilter, List.append_nil]
  rfl

theorem cacheBefore_of_early {start : Finset Page} {moves : List (Move Page)} {s : Time}
    (hearly : ∀ mv ∈ moves, mv.time < s) :
    DeadlineLowerBound.cacheBefore start moves s = cacheAfter start moves := by
  rw [DeadlineLowerBound.cacheBefore, List.filter_eq_self.mpr fun mv hmv => by
    simpa using hearly mv hmv]

/-- **Moving a witness from `now` to `t`**, making the moves `extra` at `t`. -/
theorem Witness.extend {start : Finset Page} {now t : Time} {O O' : Spec Page → Prop}
    {K : Finset Page} {c : ℕ} (w : Witness start now O K c) (ht : now ≤ t)
    (extra : List (Move Page)) (hvalid : ValidMoves K extra)
    (htc : ∀ mv ∈ extra, mv.time = t)
    (hO : ∀ r, O' r → r.arrival ≤ t ∧
      (((∃ mv ∈ extra, mv.fetched = r.page) ∧ t ≤ r.deadline) ∨
        (r.page ∈ K ∧ now < r.arrival) ∨
        ∃ r₀, O r₀ ∧ r₀.page = r.page ∧ r₀.arrival = r.arrival ∧
          (r₀.deadline ≤ r.deadline ∨ now ≤ r.deadline))) :
    Witness start t O' (cacheAfter K extra) (c + extra.length) := by
  obtain ⟨moves, hval, hchrono, htimes, hlen, hcache, hserves⟩ := w
  refine ⟨moves ++ extra, validMoves_append hval (hcache ▸ hvalid), ?_, ?_, ?_,
    by rw [cacheAfter_append, hcache], ?_⟩
  · refine List.pairwise_append.mpr ⟨hchrono, ?_, ?_⟩
    · exact List.Pairwise.imp_of_mem (fun ha hb _ => by rw [htc _ ha, htc _ hb])
        (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    · intro a ha b hb
      rw [htc b hb]
      exact (htimes a ha).trans ht
  · intro mv hmv
    rcases List.mem_append.mp hmv with hmv | hmv
    · exact (htimes mv hmv).trans ht
    · exact (htc mv hmv).le
  · simpa using hlen
  · intro r hr
    obtain ⟨harr, hcase⟩ := hO r hr
    have hlate : ∀ mv ∈ extra, r.arrival ≤ mv.time := fun mv hmv => (htc mv hmv) ▸ harr
    rcases hcase with ⟨⟨mv, hmv, hf⟩, hdl⟩ | ⟨hK, hnew⟩ | ⟨r₀, hr₀, hpage, harr₀, hdl⟩
    · exact Or.inr ⟨mv, List.mem_append_right _ hmv, hf, (htc mv hmv) ▸ harr,
        (htc mv hmv) ▸ hdl⟩
    · left
      rw [cacheBefore_append_late hlate, cacheBefore_of_early fun mv hmv =>
        (htimes mv hmv).trans_lt hnew, hcache]
      exact hK
    · rcases hserves r₀ hr₀ with hhit | ⟨mv, hmv, hf, ha, hd⟩
      · left
        rw [cacheBefore_append_late hlate, ← hpage, ← harr₀]
        exact hhit
      · refine Or.inr ⟨mv, List.mem_append_left _ hmv, hf.trans hpage, harr₀ ▸ ha, ?_⟩
        rcases hdl with hdl | hdl
        · exact hd.trans hdl
        · exact (htimes mv hmv).trans hdl

/-- `extend` by passing through a list of pages at `t`. -/
theorem Witness.advance {start : Finset Page} {now t : Time} {O O' : Spec Page → Prop}
    {K : Finset Page} {c : ℕ} (w : Witness start now O K c) (ht : now ≤ t)
    (z : Page) (P : List Page) (hvalid : ValidMoves K (chain t z P))
    (hO : ∀ r, O' r → r.arrival ≤ t ∧
      ((r.page ∈ P ∧ t ≤ r.deadline) ∨ (r.page ∈ K ∧ now < r.arrival) ∨
        ∃ r₀, O r₀ ∧ r₀.page = r.page ∧ r₀.arrival = r.arrival ∧
          (r₀.deadline ≤ r.deadline ∨ now ≤ r.deadline))) :
    Witness start t O' (cacheAfter K (chain t z P)) (c + P.length) := by
  rw [← length_chain t P z]
  refine w.extend ht _ hvalid (time_chain t P z) fun r hr => ?_
  obtain ⟨h1, h2⟩ := hO r hr
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨hP, hdl⟩ | h | h
  · exact Or.inl ⟨fetched_chain t P z _ hP, hdl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- `extend` without moving. -/
theorem Witness.wait {start : Finset Page} {now t : Time} {O O' : Spec Page → Prop}
    {K : Finset Page} {c : ℕ} (w : Witness start now O K c) (ht : now ≤ t)
    (hO : ∀ r, O' r → r.arrival ≤ t ∧
      ((r.page ∈ K ∧ now < r.arrival) ∨
        ∃ r₀, O r₀ ∧ r₀.page = r.page ∧ r₀.arrival = r.arrival ∧
          (r₀.deadline ≤ r.deadline ∨ now ≤ r.deadline))) :
    Witness start t O' K c := by
  simpa using w.extend ht [] trivial (by simp) fun r hr => by
    obtain ⟨h1, h2⟩ := hO r hr
    exact ⟨h1, Or.inr h2⟩

/-! ## Reaching any cache -/

/-- Any cache of the same size is reachable at time `0`. -/
theorem exists_moves_to : ∀ (n : ℕ) (K₁ K₂ : Finset Page), K₁.card = K₂.card →
    (K₂ \ K₁).card = n →
    ∃ moves : List (Move Page), ValidMoves K₁ moves ∧ (∀ mv ∈ moves, mv.time = 0) ∧
      moves.length = n ∧ cacheAfter K₁ moves = K₂ := by
  intro n
  induction n with
  | zero =>
      intro K₁ K₂ hcard hn
      have hsub : K₂ ⊆ K₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
      exact ⟨[], trivial, by simp, rfl, (Finset.eq_of_subset_of_card_le hsub hcard.le).symm⟩
  | succ n ih =>
      intro K₁ K₂ hcard hn
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (K₂ \ K₁).card)
      have hsym : (K₁ \ K₂).card = (K₂ \ K₁).card := by
        have h1 := Finset.card_sdiff_add_card_inter K₁ K₂
        have h2 := Finset.card_sdiff_add_card_inter K₂ K₁
        rw [Finset.inter_comm] at h2
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (K₁ \ K₂).card)
      rw [Finset.mem_sdiff] at hx hy
      set K' := insert x (K₁.erase y)
      have hx' : x ∉ K₁.erase y := fun h => hx.2 (Finset.mem_of_mem_erase h)
      have hcard' : K'.card = K₂.card := by
        rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hy.1, ← hcard]
        have : 0 < K₁.card := Finset.card_pos.mpr ⟨y, hy.1⟩
        omega
      have hdiff : K₂ \ K' = (K₂ \ K₁).erase x := by
        ext w
        simp only [K', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hnot⟩
          push_neg at hnot
          refine ⟨hnot.1, hw, fun h => ?_⟩
          exact hnot.2 (fun hwy => hy.2 (hwy ▸ hw)) h
        · rintro ⟨hwx, hw, hnot⟩
          exact ⟨hw, by tauto⟩
      obtain ⟨moves, hvalid, htime, hlen, hcache⟩ := ih K' K₂ hcard'
        (by rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx)]; omega)
      refine ⟨⟨0, x, y⟩ :: moves, ⟨hy.1, hx.2, hvalid⟩, ?_, by simp [hlen], hcache⟩
      intro mv hmv
      rcases List.mem_cons.mp hmv with rfl | hmv
      · rfl
      · exact htime mv hmv

/-! ## Back to `Model.lean` -/

theorem cacheBefore_buildSchedule_le {start : Finset Page} {moves : List (Move Page)}
    (hchrono : moves.Pairwise fun earlier later => earlier.time ≤ later.time) (t : Time) :
    (buildSchedule start moves).cacheBefore t = DeadlineLowerBound.cacheBefore start moves t := by
  unfold Schedule.cacheBefore buildSchedule DeadlineLowerBound.cacheBefore
  induction moves generalizing start with
  | nil => rfl
  | cons mv rest ih =>
      rw [List.pairwise_cons] at hchrono
      by_cases htime : mv.time < t
      · simpa [moveEvents, htime, cacheAfter] using ih hchrono.2
      · have hlate : ∀ candidate ∈ rest, ¬ candidate.time < t :=
          fun candidate hcandidate hlt => htime ((hchrono.1 candidate hcandidate).trans_lt hlt)
        rw [List.filter_cons_of_neg (by simpa using htime),
          List.filter_eq_nil_iff.mpr (fun candidate hcandidate => by
            simpa using hlate candidate hcandidate)]
        simp only [moveEvents, List.foldl_cons, if_neg htime]
        exact foldl_late t _ rest start hlate

theorem pairwise_moveEvents_le (cache : Finset Page) {moves : List (Move Page)}
    (hchrono : moves.Pairwise fun earlier later => earlier.time ≤ later.time) :
    (moveEvents cache moves).Pairwise fun earlier later => earlier.time ≤ later.time := by
  have h : (moves.map fun mv => (mv.time, mv.fetched)).Pairwise fun x y => x.1 ≤ y.1 :=
    List.pairwise_map.mpr hchrono
  rw [← map_moveEvents cache, List.pairwise_map] at h
  exact h

/-- **A move list serving every spec is a feasible schedule meeting every deadline.** -/
theorem exists_schedule_of_moves (S : Setup Page) {specs : List (Spec Page)}
    {chrono : specs.Pairwise fun first second => first.arrival ≤ second.arrival}
    {moves : List (Move Page)} (hvalid : ValidMoves S.init.toFinset moves)
    (hchrono : moves.Pairwise fun a b => a.time ≤ b.time)
    (hserves : ∀ r ∈ specs, Serves S.init.toFinset moves r) :
    ∃ schedule : Schedule Page, schedule.Feasible (instanceOf S specs chrono) ∧
      schedule.totalCost (instanceOf S specs chrono) ≤ moves.length ∧
      ∀ request ∈ (instanceOf S specs chrono).requests, schedule.requestCost request = 0 := by
  set schedule := buildSchedule S.init.toFinset moves
  have hservice : ∀ r ∈ specs, (schedule.serviceCandidates r.toRequest).Nonempty ∧
      schedule.requestCost r.toRequest = 0 := by
    intro r hr
    obtain ⟨time, hmem, hfree⟩ : ∃ time ∈ schedule.serviceCandidates r.toRequest,
        r.toRequest.delay (time - r.toRequest.arrival) = 0 := by
      rcases hserves r hr with hhit | ⟨mv, hmv, hpage, hafter, hbefore⟩
      · refine ⟨r.toRequest.arrival, ?_, by rw [tsub_self, r.toRequest.delay_zero]⟩
        rw [Schedule.serviceCandidates, if_pos (by
          rw [cacheBefore_buildSchedule_le hchrono]; exact hhit)]
        exact Finset.mem_insert_self _ _
      · obtain ⟨event, hevent, htime, hfetched⟩ := mem_moveEvents (cache := S.init.toFinset) hmv
        refine ⟨event.time, mem_serviceCandidates_of_mem_events _ _ hevent (htime ▸ hafter)
          (hfetched.trans hpage).symm, ?_⟩
        change event.time - r.arrival - (r.deadline - r.arrival) = 0
        rw [tsub_eq_zero_iff_le, htime]
        exact tsub_le_tsub_right hbefore _
    exact ⟨⟨time, hmem⟩, le_antisymm
      ((requestCost_le_of_mem_serviceCandidates _ _ hmem).trans hfree.le) (zero_le _)⟩
  have hcard : S.init.toFinset.card ≤ S.k :=
    (List.toFinset_card_le _).trans S.init_length.le
  have hreq : ∀ request ∈ (instanceOf S specs chrono).requests,
      ∃ r ∈ specs, request = r.toRequest := by
    intro request hrequest
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrequest
    exact ⟨r, hr, rfl⟩
  refine ⟨schedule, ⟨rfl, pairwise_moveEvents_le _ hchrono,
    validTransitions_moveEvents _ _ hvalid, fun event hevent =>
      (card_of_mem_moveEvents _ _ hvalid event hevent).trans_le hcard,
    fun request hrequest => ?_⟩, ?_, fun request hrequest => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hreq request hrequest
    exact (hservice r hr).1
  · have hdelay : schedule.totalDelay (instanceOf S specs chrono) = 0 :=
      List.sum_eq_zero fun cost hcost => by
        obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hcost
        obtain ⟨r, hr, rfl⟩ := hreq request hrequest
        exact (hservice r hr).2
    have hlength : (moveEvents S.init.toFinset moves).length = moves.length := by
      simpa using congrArg List.length (map_moveEvents S.init.toFinset moves)
    rw [Schedule.totalCost, hdelay, add_zero, Schedule.fetchCount]
    exact_mod_cast hlength.le
  · obtain ⟨r, hr, rfl⟩ := hreq request hrequest
    exact (hservice r hr).2

end
end PagingWithDelay.NonclairvoyantLowerBound
