import Std

/-!
# A counterexample to the 5 × 5 containment conjecture

Source: Contracter, Mathematics Stack Exchange, question 5158273, Conjecture B
https://math.stackexchange.com/questions/5158273 (11 December 2026).

The first endpoint of a move is x and the second is the highlighted cell h.
The specification below uses predicates on the full integer lattice. The finite
checker has a proof of soundness, including completeness of its search for
alternatives in the forcing rule. Only Lean's standard library is needed.
Tested with Lean 4.37.1. Run with `lean Domino.lean`.
-/

namespace Domino

abbrev Cell := Int × Int
abbrev Move := Cell × Cell
abbrev Region := Cell → Prop

def Adj (u v : Cell) : Prop :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

def Horizontal (d : Move) : Prop := d.1.1 = d.2.1

def Apart (p q : Cell) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2

def Full (s : Region) (p : Cell) : Prop :=
  s p ∧ s (p.1 + 1, p.2) ∧ s (p.1, p.2 + 1) ∧ s (p.1 + 1, p.2 + 1)

structure State where
  occ : Region
  last : Move
  prior : Region

def start (d : Move) : State :=
  ⟨fun p => p = d.1 ∨ p = d.2, d, fun _ => False⟩

def add (s : State) (d : Move) : Region :=
  fun p => p = d.1 ∨ p = d.2 ∨ s.occ p

def fresh (s : State) (d : Move) : Region :=
  fun p => Full (add s d) p ∧ ¬Full s.occ p

def completes (s : State) (d : Move) : Prop := ∃ p, fresh s d p

/-- Remember the entire last nonempty batch, even across several quiet turns. -/
def step (s : State) (d : Move) : State :=
  ⟨add s d, d, fun p => fresh s d p ∨ (¬completes s d ∧ s.prior p)⟩

def Admissible (s : State) (d : Move) : Prop :=
  Adj d.1 d.2 ∧ Adj d.1 s.last.2 ∧ ¬s.occ d.1 ∧ ¬s.occ d.2

/-- Admissibility, alignment (A), and perpendicularity (P). -/
def Eligible (s : State) (d : Move) : Prop :=
  Admissible s d ∧
  ((∃ q, s.prior q) → ∀ p, fresh s d p → ∃ q, s.prior q ∧ Apart p q) ∧
  (¬completes s d → ¬(Horizontal d ↔ Horizontal s.last))

/-- Rule (F) quantifies over *all* ordered pairs of integer lattice cells. -/
def Legal (s : State) (d : Move) : Prop :=
  Eligible s d ∧ (∀ e : Move, Eligible s e → completes s e → completes s d)

def LegalFrom (s : State) : List Move → Prop
  | [] => True
  | d :: ds => Legal s d ∧ LegalFrom (step s d) ds

def Covered (s : State) (origin : Cell) : Prop :=
  ∀ i j : Fin 5, s.occ (origin.1 + i.val, origin.2 + j.val)

/-- The question for finite plays, at the end of any nonempty prefix. -/
def ConjectureB : Prop :=
  ∀ (d : Move) (ds : List Move), Adj d.1 d.2 → LegalFrom (start d) ds →
    ∀ origin, ¬Covered (ds.foldl step (start d)) origin

namespace Check

structure Board where
  occ : List Cell
  last : Move
  prior : List Cell

def lift (b : Board) : State := ⟨fun p => p ∈ b.occ, b.last, fun p => p ∈ b.prior⟩
def init (d : Move) : Board := ⟨[d.1, d.2], d, []⟩

def corners (u : Cell) : List Cell :=
  [u, (u.1 - 1, u.2), (u.1, u.2 - 1), (u.1 - 1, u.2 - 1)]

def full (l : List Cell) (p : Cell) : Bool :=
  l.contains p && l.contains (p.1 + 1, p.2) && l.contains (p.1, p.2 + 1) &&
  l.contains (p.1 + 1, p.2 + 1)

def batch (b : Board) (d : Move) : List Cell :=
  (corners d.1 ++ corners d.2).filter fun p =>
    full (d.1 :: d.2 :: b.occ) p && !(full b.occ p)

def next (b : Board) (d : Move) : Board :=
  let c := batch b d
  ⟨d.1 :: d.2 :: b.occ, d, if c.isEmpty then b.prior else c⟩

def near (u : Cell) : List Cell :=
  [(u.1+1,u.2), (u.1-1,u.2), (u.1,u.2+1), (u.1,u.2-1)]

def choices (b : Board) : List Move :=
  (near b.last.2).flatMap fun x => (near x).map fun h => (x,h)

def eligible (b : Board) (d : Move) : Bool :=
  let c := batch b d
  (near d.2).contains d.1 && (near b.last.2).contains d.1 &&
  !(b.occ.contains d.1) && !(b.occ.contains d.2) &&
  (b.prior.isEmpty || c.all fun p => b.prior.any fun q => p.1 != q.1 && p.2 != q.2) &&
  (!c.isEmpty || ((d.1.1 == d.2.1) != (b.last.1.1 == b.last.2.1)))

def legal (b : Board) (d : Move) : Bool :=
  eligible b d &&
  (!(batch b d).isEmpty || (choices b).all fun e => (batch b e).isEmpty || !(eligible b e))

def verify (b : Board) : List Move → Bool
  | [] => true
  | d :: ds => legal b d && verify (next b d) ds

theorem lift_init (d : Move) : lift (init d) = start d := by
  simp [lift, init, start]

theorem mem_near (u v : Cell) : u ∈ near v ↔ Adj u v := by
  simp [near, Adj, Prod.ext_iff]
  omega

theorem choice_complete (b : Board) (e : Move) (h : Admissible (lift b) e) :
    e ∈ choices b := by
  exact List.mem_flatMap.mpr ⟨e.1, (mem_near _ _).mpr h.2.1, List.mem_map.mpr
    ⟨e.2, (mem_near _ _).mpr (by
      have := h.1
      unfold Adj at *
      omega), rfl⟩⟩

theorem full_spec (l : List Cell) (p : Cell) : full l p = true ↔ Full (· ∈ l) p := by
  simp [full, Full, and_assoc]

theorem mem_batch (b : Board) (d : Move) (p : Cell) :
    p ∈ batch b d ↔ fresh (lift b) d p := by
  have hc : fresh (lift b) d p → p ∈ corners d.1 ++ corners d.2 := by
    intro h
    apply Classical.byContradiction
    intro hnot
    apply h.2
    have hf := h.1
    simp only [Full, add] at hf ⊢
    simp [corners, Prod.ext_iff] at hnot
    simp only [Prod.ext_iff] at hf
    rcases hf with ⟨a, b', c, e⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases a with a|a|a <;> first | exact a | omega
    · rcases b' with a|a|a <;> first | exact a | omega
    · rcases c with a|a|a <;> first | exact a | omega
    · rcases e with a|a|a <;> first | exact a | omega
  rw [batch, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    full_spec, full_spec]
  have hl : (fun t => t ∈ d.1 :: d.2 :: b.occ) = add (lift b) d := by
    funext t
    simp [add, lift]
  rw [hl]
  exact and_iff_right_of_imp hc

theorem nonempty (l : List Cell) : l ≠ [] ↔ ∃ p, p ∈ l := by
  cases l <;> simp

theorem completes_iff (b : Board) (d : Move) :
    batch b d ≠ [] ↔ completes (lift b) d := by
  simp only [nonempty, mem_batch, completes]

theorem lift_next (b : Board) (d : Move) : lift (next b d) = step (lift b) d := by
  have ho : (fun t => t ∈ d.1 :: d.2 :: b.occ) = add (lift b) d := by
    funext t
    simp [add, lift]
  have hp : (fun p => p ∈ (if (batch b d).isEmpty then b.prior else batch b d)) =
      (step (lift b) d).prior := by
    funext p
    apply propext
    change _ ↔ fresh (lift b) d p ∨ (¬completes (lift b) d ∧ p ∈ b.prior)
    rw [← mem_batch, ← completes_iff]
    by_cases h : batch b d = [] <;> simp [h]
  show State.mk _ _ _ = State.mk _ _ _
  simp only [lift, next] at *
  rw [ho, hp]
  rfl

theorem eligible_spec (b : Board) (d : Move) :
    eligible b d = true ↔ Eligible (lift b) d := by
  simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, mem_near,
    Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true, List.any_eq_true,
    List.isEmpty_iff, bne_iff_ne, mem_batch, completes_iff]
  have ht : ((d.1.1 == d.2.1) ≠ (b.last.1.1 == b.last.2.1)) ↔
      ¬(Horizontal d ↔ Horizontal b.last) := by
    rw [Ne, Bool.eq_iff_iff]
    simp [Horizontal]
  have he : (b.prior = []) ↔ ¬∃ q, (lift b).prior q := by
    change b.prior = [] ↔ ¬∃ q, q ∈ b.prior
    rw [← nonempty, Classical.not_not]
  rw [ht, he]
  simp only [Eligible, Admissible, Apart, and_assoc]
  simp only [lift]
  grind

theorem legal_sound (b : Board) (d : Move) (ok : legal b d = true) :
    Legal (lift b) d := by
  obtain ⟨hd, hf⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(eligible_spec b d).mp hd, ?_⟩
  intro e he hc
  rcases Bool.or_eq_true_iff.mp hf with h|h
  · exact (completes_iff b d).mp (List.isEmpty_eq_false_iff.mp (by simpa using h))
  · have ha := List.all_eq_true.mp h e (choice_complete b e he.1)
    have hne := (completes_iff b e).mpr hc
    have hb := (eligible_spec b e).mpr he
    simp [hb,hne] at ha

theorem verify_sound (b : Board) (ds : List Move) (ok : verify b ds = true) :
    LegalFrom (lift b) ds := by
  induction ds generalizing b with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨legal_sound b d h1, lift_next b d ▸ ih (next b d) h2⟩

theorem lift_fold (b : Board) (ds : List Move) :
    lift (ds.foldl next b) = ds.foldl step (lift b) := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => rw [List.foldl_cons, List.foldl_cons, ih, lift_next]

end Check

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Short

def first : Move := ((2, 5), (2, 6))
def rest : List Move := [
  ((3, 6), (3, 5)), ((3, 4), (4, 4)), ((4, 5), (5, 5)),
  ((6, 5), (6, 6)), ((7, 6), (7, 5)), ((7, 4), (8, 4)),
  ((8, 3), (7, 3)), ((6, 3), (6, 2)), ((7, 2), (7, 1)),
  ((7, 0), (6, 0)), ((5, 0), (5, -1)), ((4, -1), (4, 0)),
  ((4, 1), (3, 1)), ((3, 0), (2, 0)), ((1, 0), (1, -1)),
  ((0, -1), (0, 0)), ((0, 1), (-1, 1)), ((-1, 2), (0, 2)),
  ((0, 3), (0, 4)), ((1, 4), (2, 4)), ((2, 3), (1, 3)),
  ((1, 2), (1, 1)), ((2, 1), (2, 2)), ((3, 2), (4, 2)),
  ((4, 3), (3, 3))]

theorem legal_rest : LegalFrom (start first) rest := by
  rw [← Check.lift_init]
  apply Check.verify_sound
  decide +kernel

theorem covered : Covered (rest.foldl step (start first)) (0,0) := by
  rw [← Check.lift_init, ← Check.lift_fold]
  unfold Covered Check.lift
  decide +kernel

end Short

theorem not_conjectureB : ¬ConjectureB := by
  intro h
  exact h Short.first Short.rest (by unfold Adj Short.first; decide) Short.legal_rest (0,0) Short.covered

#print axioms not_conjectureB

/-! ## Locality for extending the witness forever

The highlighted cell will be in row 0 or above (in local coordinates).
Any admissible move reaches at most row 2. Any newly completed block meets
one of its cells, so row 3 is the last row that can affect this turn.
The prior batch is retained in full.
-/

namespace Tail

def shift (o p : Cell) : Cell := (o.1 + p.1, o.2 + p.2)
def moved (o : Cell) (d : Move) : Move := (shift o d.1, shift o d.2)

theorem onto (o p : Cell) : ∃ q, shift o q = p := by
  exact ⟨(p.1 - o.1, p.2 - o.2), by simp [shift, Prod.ext_iff]; omega⟩

theorem onto_move (o : Cell) (d : Move) : ∃ e, moved o e = d := by
  obtain ⟨u,hu⟩ := onto o d.1
  obtain ⟨v,hv⟩ := onto o d.2
  exact ⟨(u,v), by simp [moved, hu, hv]⟩

theorem some_shift (o : Cell) (P : Cell → Prop) :
    (∃ p, P p) ↔ ∃ p, P (shift o p) := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨q,rfl⟩ := onto o p
    exact ⟨q,h⟩
  · rintro ⟨p,h⟩
    exact ⟨_,h⟩

theorem all_shift (o : Cell) (P : Cell → Prop) :
    (∀ p, P p) ↔ ∀ p, P (shift o p) := by
  constructor
  · exact fun h _ => h _
  · intro h p
    obtain ⟨q,rfl⟩ := onto o p
    exact h q

@[simp] theorem shift_eq (o p q : Cell) : shift o p = shift o q ↔ p = q := by
  simp [shift, Prod.ext_iff]

@[simp] theorem shift_adj (o p q : Cell) : Adj (shift o p) (shift o q) ↔ Adj p q := by
  simp [Adj, shift, Int.add_sub_add_left]

@[simp] theorem shift_apart (o p q : Cell) : Apart (shift o p) (shift o q) ↔ Apart p q := by
  simp [Apart, shift]

@[simp] theorem shift_horiz (o : Cell) (d : Move) :
    Horizontal (moved o d) ↔ Horizontal d := by
  simp [Horizontal, moved, shift]

structure Fits (o : Cell) (s t : State) : Prop where
  last : s.last = moved o t.last
  occ : ∀ p : Cell, p.1 ≤ 3 → (s.occ (shift o p) ↔ t.occ p)
  prior : ∀ p, s.prior (shift o p) ↔ t.prior p

variable {o : Cell} {s t : State} {d : Move}

theorem Fits.clip {b a : Check.Board}
    (last : b.last = moved o a.last)
    (occ : b.occ.filter (fun p => decide (p.1 ≤ o.1 + 3)) = a.occ.map (shift o))
    (prior : b.prior = a.prior.map (shift o)) :
    Fits o (Check.lift b) (Check.lift a) := by
  refine ⟨last, ?_, ?_⟩
  · intro p hp
    have hrow : (shift o p).1 ≤ o.1 + 3 := by simp [shift, hp]
    have h := congrArg (fun l : List Cell => shift o p ∈ l) occ
    simpa [hrow, Check.lift] using Iff.of_eq h
  · intro p
    simp only [Check.lift, prior, List.mem_map, shift_eq, exists_eq_right]

theorem Fits.add_iff (m : Fits o s t) (d : Move) (p : Cell) (hp : p.1 ≤ 3) :
    add s (moved o d) (shift o p) ↔ add t d p := by
  simp [add, moved, m.occ p hp]

theorem full_shift {v w : Region} (p : Cell) (hp : p.1 ≤ 2)
    (h : ∀ u : Cell, u.1 ≤ 3 → (v (shift o u) ↔ w u)) :
    Full v (shift o p) ↔ Full w p := by
  have h0 := h p (by omega)
  have h1 := h (p.1+1,p.2) (by change p.1+1 ≤ 3; omega)
  have h2 := h (p.1,p.2+1) (by exact Int.le_trans hp (by decide))
  have h3 := h (p.1+1,p.2+1) (by change p.1+1 ≤ 3; omega)
  unfold Full
  simp only [shift, Int.add_assoc] at *
  rw [h0,h1,h2,h3]

theorem stale (s : State) (d : Move) (p : Cell)
    (hx : d.1.1 < p.1) (hy : d.2.1 < p.1) : ¬fresh s d p := by
  rintro ⟨hf, hn⟩
  apply hn
  have hh (u : Cell) (h : p.1 ≤ u.1) (ha : add s d u) : s.occ u := by
    rcases ha with rfl | rfl | hu
    · omega
    · omega
    · exact hu
  exact ⟨hh p (by omega) hf.1,
    hh _ (by show p.1 ≤ p.1+1; omega) hf.2.1, hh _ (by exact Int.le_refl _) hf.2.2.1,
    hh _ (by show p.1 ≤ p.1+1; omega) hf.2.2.2⟩

def InRange (d : Move) : Prop := d.1.1 ≤ 2 ∧ d.2.1 ≤ 2

theorem reach (hr : t.last.2.1 ≤ 0) (hd : Adj d.1 d.2) (hx : Adj d.1 t.last.2) :
    InRange d := by
  unfold InRange
  unfold Adj at *
  omega

theorem Fits.fresh_iff (m : Fits o s t) (hd : InRange d) (p : Cell) :
    fresh s (moved o d) (shift o p) ↔ fresh t d p := by
  by_cases hp : p.1 ≤ 2
  · unfold fresh
    rw [full_shift p hp (m.add_iff d), full_shift p hp m.occ]
  · unfold InRange at hd
    have h1 : ¬fresh s (moved o d) (shift o p) := by
      apply stale <;> simp only [moved, shift] <;> omega
    have h2 := stale t d p (by omega) (by omega)
    simp [h1,h2]

theorem Fits.completes_iff (m : Fits o s t) (hd : InRange d) :
    completes s (moved o d) ↔ completes t d := by
  unfold completes
  rw [some_shift o]
  simp only [m.fresh_iff hd]

theorem Fits.advance (m : Fits o s t) (hd : InRange d) :
    Fits o (step s (moved o d)) (step t d) := by
  refine ⟨rfl, m.add_iff d, ?_⟩
  intro p
  simp only [step, m.fresh_iff hd, m.completes_iff hd, m.prior]

theorem Fits.eligible_iff (m : Fits o s t) (hd : InRange d) :
    Eligible s (moved o d) ↔ Eligible t d := by
  have ha : Admissible s (moved o d) ↔ Admissible t d := by
    have hx := m.occ d.1 (Int.le_trans hd.1 (by decide))
    have hy := m.occ d.2 (Int.le_trans hd.2 (by decide))
    simp only [Admissible, m.last, moved, shift_adj, hx, hy]
  have hb : (∃ q, s.prior q) ↔ ∃ q, t.prior q := by
    rw [some_shift o]
    simp only [m.prior]
  have hc (p : Cell) :
      (∃ q, s.prior q ∧ Apart (shift o p) q) ↔ (∃ q, t.prior q ∧ Apart p q) := by
    rw [some_shift o]
    simp only [m.prior, shift_apart]
  unfold Eligible
  rw [ha, hb, all_shift o, m.completes_iff hd, m.last, shift_horiz, shift_horiz]
  simp only [m.fresh_iff hd, hc]

theorem Fits.legal (m : Fits o s t) (hr : t.last.2.1 ≤ 0) (ok : Legal t d) :
    Legal s (moved o d) := by
  have hd := reach hr ok.1.1.1 ok.1.1.2.1
  refine ⟨(m.eligible_iff hd).mpr ok.1, ?_⟩
  intro e he hc
  obtain ⟨v,rfl⟩ := onto_move o e
  have ha := he.1
  simp only [Admissible, m.last, moved, shift_adj] at ha
  have hv := reach hr ha.1 ha.2.1
  exact (m.completes_iff hd).mpr
    (ok.2 v ((m.eligible_iff hv).mp he) ((m.completes_iff hv).mp hc))

theorem Fits.recenter {u : State} {f : Cell} (m : Fits o s t)
    (mf : Fits f t u) (hf : f.1 ≤ 0) : Fits (shift o f) s u := by
  have assoc (p : Cell) : shift (shift o f) p = shift o (shift f p) := by
    simp [shift, Int.add_assoc]
  constructor
  · rw [m.last, mf.last]
    simp only [moved, assoc]
  · intro p hp
    rw [assoc, m.occ _ (by simp only [shift]; omega), mf.occ p hp]
  · intro p
    rw [assoc, m.prior, mf.prior]

/-! A self-reproducing configuration. After these three moves the same
local state is visible three rows up and one column to the left. -/

def tip : Check.Board :=
  ⟨[(1,0),(0,0),(2,-1),(1,-1),(2,1),(2,0),(3,1)], ((1,0),(0,0)), [(1,-1)]⟩
def one : Move := ((-1,0),(-1,-1))
def two : Move := ((-1,-2),(-2,-2))
def three : Move := ((-2,-1),(-3,-1))

def t0 := Check.lift tip
def t1 := step t0 one
def t2 := step t1 two
def t3 := step t2 three

theorem pattern : Legal t0 one ∧ Legal t1 two ∧ Legal t2 three := by
  have h : LegalFrom t0 [one,two,three] := by
    apply Check.verify_sound
    decide +kernel
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem repeats : Fits (-3,-1) t3 t0 := by
  unfold t3 t2 t1 t0
  rw [← Check.lift_next, ← Check.lift_next, ← Check.lift_next]
  apply Fits.clip <;> decide +kernel

end Tail

/-! ## An infinite play with a filled square already on turn 29 -/

def Edge (s t : State) : Prop := ∃ d, Legal s d ∧ t = step s d

def Runs (f : Nat → State) : Prop := ∀ i, Edge (f i) (f (i+1))

def InfinitePlay (f : Nat → State) : Prop :=
  (∃ d : Move, Adj d.1 d.2 ∧ f 0 = start d) ∧ Runs f

def Continues (s : State) : Prop := ∃ f : Nat → State, f 0 = s ∧ Runs f

namespace Tail

def Live (s : State) : Prop := ∃ o, Fits o s t0 ∨ Fits o s t1 ∨ Fits o s t2

theorem progress (s : State) (h : Live s) : ∃ t, Edge s t ∧ Live t := by
  obtain ⟨o, h|h|h⟩ := h
  · refine ⟨_, ⟨moved o one, h.legal (by decide) pattern.1, rfl⟩, o, Or.inr (Or.inl ?_)⟩
    exact h.advance (d := one) (by unfold InRange one; decide)
  · refine ⟨_, ⟨moved o two, h.legal (by decide) pattern.2.1, rfl⟩, o, Or.inr (Or.inr ?_)⟩
    exact h.advance (d := two) (by unfold InRange two; decide)
  · refine ⟨_, ⟨moved o three, h.legal (by decide) pattern.2.2, rfl⟩, shift o (-3,-1),
      Or.inl ?_⟩
    exact (h.advance (d := three) (by unfold InRange three; decide)).recenter repeats (by decide)

theorem forever {s : State} (h : Live s) : Continues s := by
  let nextLive : {s // Live s} → {s // Live s} := fun x =>
    ⟨(progress x.val x.property).choose, (progress x.val x.property).choose_spec.2⟩
  let seq : Nat → {s // Live s} := Nat.rec ⟨s, h⟩ (fun _ x => nextLive x)
  refine ⟨fun n => (seq n).val, rfl, ?_⟩
  intro n
  exact (progress (seq n).val (seq n).property).choose_spec.1

end Tail

theorem prepend {s : State} {d : Move} {f : Nat → State} (hd : Legal s d)
    (h0 : f 0 = step s d) (hr : Runs f) : Runs (fun n => Nat.casesOn n s f) := by
  intro n
  cases n with
  | zero => exact ⟨d, hd, h0⟩
  | succ n => exact hr n

theorem extend {s : State} {ds : List Move} (h : LegalFrom s ds)
    (hc : Continues (ds.foldl step s)) :
    ∃ f, f 0 = s ∧ Runs f ∧ f ds.length = ds.foldl step s := by
  induction ds generalizing s with
  | nil =>
    obtain ⟨f,hf,hr⟩ := hc
    exact ⟨f,hf,hr,hf⟩
  | cons d ds ih =>
    obtain ⟨f,hf,hr,hend⟩ := ih h.2 hc
    exact ⟨fun n => Nat.casesOn n s f, rfl, prepend h.1 hf hr, hend⟩

theorem continues_of_prefix {s : State} {ds : List Move} (h : LegalFrom s ds)
    (hc : Continues (ds.foldl step s)) : Continues s := by
  obtain ⟨f,hf,hr,_⟩ := extend h hc
  exact ⟨f,hf,hr⟩

namespace Long
def first : Move := ((11, -2), (11, -1))
def upto29 : List Move := [
  ((10, -1), (10, -2)), ((10, -3), (9, -3)), ((9, -2), (8, -2)),
  ((7, -2), (7, -3)), ((7, -4), (8, -4)), ((8, -5), (7, -5)),
  ((6, -5), (6, -6)), ((7, -6), (7, -7)), ((7, -8), (6, -8)),
  ((5, -8), (5, -9)), ((6, -9), (6, -10)), ((6, -11), (7, -11)),
  ((7, -10), (8, -10)), ((9, -10), (9, -9)), ((10, -9), (10, -10)),
  ((10, -11), (11, -11)), ((11, -10), (12, -10)), ((13, -10), (13, -9)),
  ((12, -9), (12, -8)), ((11, -8), (10, -8)), ((9, -8), (8, -8)),
  ((8, -7), (8, -6)), ((9, -6), (9, -7)), ((10, -7), (11, -7)),
  ((11, -6), (10, -6)), ((10, -5), (9, -5)), ((9, -4), (10, -4)),
  ((11, -4), (11, -5))]
def exitPath : List Move := [
  ((12, -5), (12, -4)), ((12, -3), (13, -3)), ((13, -2), (12, -2)),
  ((12, -1), (12, 0)), ((12, 1), (11, 1)), ((10, 1), (10, 2)),
  ((9, 2), (9, 1)), ((9, 0), (8, 0)), ((8, 1), (7, 1)),
  ((6, 1), (6, 2)), ((5, 2), (5, 1)), ((5, 0), (4, 0)),
  ((4, 1), (3, 1)), ((2, 1), (2, 0)), ((2, -1), (1, -1)),
  ((1, 0), (0, 0))]

def turn29 := upto29.foldl step (start first)
def turn45 := exitPath.foldl step turn29

theorem firstPart : LegalFrom (start first) upto29 := by
  rw [← Check.lift_init]
  apply Check.verify_sound
  decide +kernel

theorem square29 : Covered turn29 (7,-8) := by
  unfold turn29
  rw [← Check.lift_init, ← Check.lift_fold]
  unfold Covered Check.lift
  decide +kernel

theorem secondPart : LegalFrom turn29 exitPath := by
  unfold turn29
  rw [← Check.lift_init, ← Check.lift_fold]
  apply Check.verify_sound
  decide +kernel

theorem tip45 : Tail.Fits (0,0) turn45 Tail.t0 := by
  unfold turn45 turn29 Tail.t0
  rw [← Check.lift_init, ← Check.lift_fold, ← Check.lift_fold]
  apply Tail.Fits.clip <;> decide +kernel

end Long

/-- Stream index 0 is turn 1. Thus index 28 is the position after 29 moves. -/
theorem infinite_counterexample :
    ∃ f : Nat → State, InfinitePlay f ∧ Covered (f 28) (7,-8) := by
  have h45 : Continues Long.turn45 :=
    Tail.forever ⟨(0,0), Or.inl Long.tip45⟩
  have h29 : Continues Long.turn29 := continues_of_prefix Long.secondPart h45
  obtain ⟨f,hs,hr,hf⟩ := extend Long.firstPart h29
  refine ⟨f, ⟨⟨Long.first, by unfold Adj Long.first; decide, hs⟩,hr⟩, ?_⟩
  change f 28 = Long.turn29 at hf
  rw [hf]
  exact Long.square29

def InfiniteConjectureB : Prop :=
  ∀ f : Nat → State, InfinitePlay f → ∀ n o, ¬Covered (f n) o

theorem not_infiniteConjectureB : ¬InfiniteConjectureB := by
  obtain ⟨f,h,hs⟩ := infinite_counterexample
  exact fun claim => claim f h 28 (7,-8) hs

#print axioms infinite_counterexample
#print axioms not_infiniteConjectureB
end Domino
