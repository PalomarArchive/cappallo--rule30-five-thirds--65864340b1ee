module

public import Std

@[expose] public section

/-! ## An isolated black cell near the moving edge

The marker and the 8, 14, 20 bit calculation are due to bair82 with
ChatGPT and Gemini (Rule30PrizeKit PR 583). This implementation follows
Lemma 11.1 of Cappallo's preprint. It uses an unbounded integer orbit.
Only observations at the ends of the three time intervals are truncated.
-/
namespace Five

def rule (l m r : Bool) : Bool := xor l (m || r)
def evol (x : Int → Bool) : Nat → Int → Bool
  | 0 => x
  | t+1 => fun j => rule (evol x t (j-1)) (evol x t j) (evol x t (j+1))

variable (x : Int → Bool) (b : Int)

theorem evol_left_zero (hz : ∀ j < b, x j = false) (t : Nat) (j : Int)
    (lt : j < b-t) : evol x t j = false := by
  induction t generalizing j with
  | zero => exact hz j (by omega)
  | succ t ih =>
    rw [evol]
    dsimp only
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    rfl

theorem evol_left_edge (hb : x b = true) (hz : ∀ j < b, x j = false) (t : Nat) :
    evol x t (b-t) = true := by
  induction t with
  | zero => simpa [evol] using hb
  | succ t ih =>
    rw [evol]
    dsimp only
    rw [evol_left_zero x b hz _ _ (by omega), evol_left_zero x b hz _ _ (by omega),
        show b-((t+1:Nat):Int)+1=b-t by omega,ih]
    rfl

namespace Strip
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def orbit (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => let w := orbit z n
           (w <<< 2) ^^^ (w ||| (w <<< 1))

def tracks (t k z : Nat) := ∀ j : Nat, j<k → evol x t (b-t+j) = z.testBit j

theorem encode (f : Nat → Bool) (k : Nat) :
    ∃ z : Nat, z < 2^k ∧ ∀ j<k, f j = z.testBit j := by
  induction k generalizing f with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨z,h,e⟩ := ih (fun i => f (i+1))
    refine ⟨2*z+(if f 0 then 1 else 0),by rw [Nat.pow_succ];split <;> omega,?_⟩
    intro j l
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases f 0 <;> simp
    | succ j =>
      rw [Nat.testBit_succ,show (2*z+(if f 0 then 1 else 0))/2=z by split <;> omega]
      exact e j (by omega)

theorem extend {t k z : Nat} (w : tracks x b t k z) (u : Nat) :
    ∃ y : Nat, y<2^u ∧ tracks x b t (k+u) (z % 2^k + 2^k*y) := by
  obtain ⟨m,h,e⟩ := encode (fun j => evol x t (b-t+j)) (k+u)
  have eq : z % 2^k = m % 2^k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases lt : i<k
    · rw [← w i lt,← e i (by omega)]
    simp [lt]
  refine ⟨m/2^k,?_,?_⟩
  · apply (Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos k)).mpr
    rwa [Nat.mul_comm,← Nat.pow_add]
  rw [eq,Nat.mod_add_div]
  exact e

theorem run (hz : ∀ j < b, x j = false) {t k z : Nat}
    (w : tracks x b t k z) (d : Nat) : tracks x b (t+d) k (orbit z d) := by
  induction d with
  | zero => exact w
  | succ d ih =>
    intro j hj
    rw [← Nat.add_assoc t,evol]
    dsimp only
    rw [orbit,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    have bit (a : Nat) (ha : a≤j) : evol x (t+d) (b-(↑(t+d+1 : Nat):Int)+j+1-a) =
        (orbit z d).testBit (j-a) := by
      rw [show b-(↑(t+d+1 : Nat):Int)+j+1-a=b-↑(t+d : Nat)+↑(j-a : Nat) by omega]
      exact ih _ (by omega)
    have get (a : Nat) (j' : Int) (he : j'=b-(↑(t+d+1 : Nat):Int)+j+1-a) :
        evol x (t+d) j' = (decide (j≥a) && (orbit z d).testBit (j-a)) := by
      by_cases h : a≤j
      · rw [he,bit a h];simp [h]
      rw [evol_left_zero x b hz _ _ (by omega)]
      simp [show ¬j≥a from h]
    rw [get 2 _ (by omega),get 1 _ (by omega),get 0 _ (by omega)]
    simp [rule,Bool.or_comm]

def first (n : Nat) := let a := orbit (1+2*n) 8 % 256; a == 19 || a == 123
def second (a n : Nat) := [5755,10003,13179,14867].contains (orbit (a+256*n) 8 % 16384)
def three (a n : Nat) := let z := orbit (a+16384*n) 10; [4,12,18].any fun j => !(z.testBit (j-1)) && z.testBit j && !(z.testBit (j+1))

theorem check8 : (List.range 128).all first = true := by decide +kernel
theorem check14 : [19,123].all (fun a => (List.range 64).all (second a)) = true := by decide +kernel
theorem check20 : [5755,10003,13179,14867].all (fun a => (List.range 64).all (three a)) = true := by decide +kernel

theorem mark (hb : x b = true) (hz : ∀ j < b, x j = false) (t : Nat) :
    ∃ j : Nat, 1≤j ∧ j≤18 ∧ evol x (t+26) (b-↑(t+26:Nat)+j-1)=false ∧
      evol x (t+26) (b-↑(t+26:Nat)+j)=true ∧ evol x (t+26) (b-↑(t+26:Nat)+j+1)=false := by
  have seed : tracks x b t 1 1 := by
    intro j h
    obtain rfl : j=0 := by omega
    simpa using evol_left_edge x b hb hz t
  obtain ⟨p,hp,v⟩ := extend x b seed 7
  obtain ⟨q,hq,w⟩ := extend x b (run x b hz v 8) 6
  obtain ⟨r,hr,u⟩ := extend x b (run x b hz w 8) 6
  have final := run x b hz u 10
  let a := orbit (1+2*p) 8 % 256
  let c := orbit (a+256*q) 8 % 16384
  let z := orbit (c+16384*r) 10
  change tracks x b (t+26) 20 z at final
  have hp' := List.all_eq_true.mp check8 p (List.mem_range.mpr hp)
  have ap : a ∈ [19,123] := by simpa [first,a] using hp'
  have hq' := List.all_eq_true.mp (List.all_eq_true.mp check14 a ap) q (List.mem_range.mpr hq)
  have cp : c ∈ [5755,10003,13179,14867] := by simpa [second,c] using hq'
  have hr' := List.all_eq_true.mp (List.all_eq_true.mp check20 c cp) r (List.mem_range.mpr hr)
  obtain ⟨j,hj,bits⟩ := List.any_eq_true.mp hr'
  have bounds : 1≤j ∧ j≤18 := by simp at hj;omega
  refine ⟨j,bounds.1,bounds.2,?_⟩
  rw [show b-↑(t+26:Nat)+j-1=b-↑(t+26:Nat)+↑(j-1:Nat) by omega,
      show b-↑(t+26:Nat)+j+1=b-↑(t+26:Nat)+↑(j+1:Nat) by omega,
      final _ (by omega),final _ (by omega),final _ (by omega)]
  simpa [z,and_assoc] using bits
end Strip
end Five

/-! ## Edge -/

section
/-!
The marked-column application, independently of the numerical proof.
At time zero of the observation the left edge is H sites to the west.
The update and moving-edge hypotheses are stated on the visible half-plane.
The masking observation for the singleton is due to Lowry and OpenAI Codex
(Rule30PrizeKit, PR 379).
-/
namespace West
abbrev Rows := Nat → Nat → Bool

def drive (x : Rows) (east : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => x t 0 || east t
  | k+1 => x t (k+1) || x t k

def observe (x : Rows) (east : Nat → Bool) (t : Nat) :=
  (x t 0, drive x east t 0)

def rule (x : Rows) (east : Nat → Bool) : Prop :=
  ∀ t d, x t (d+1) = xor (x (t+1) d) (drive x east t d)

theorem reconstruct {x : Rows} {east : Nat → Bool} (h : rule x east)
    {i j n : Nat} (agree : ∀ t, t<n → observe x east (i+t) = observe x east (j+t)) :
    ∀ d t, d+t<n → x (i+t) d = x (j+t) d := by
  suffices aux : ∀ d t, d+t<n →
      x (i+t) d = x (j+t) d ∧ drive x east (i+t) d = drive x east (j+t) d from
    fun d t ht => (aux d t ht).1
  intro d
  induction d with
  | zero =>
    intro t ht
    exact Prod.mk.inj (agree t (by omega))
  | succ d ih =>
    intro t ht
    have curr := ih t (by omega)
    have next := (ih (t+1) (by omega)).1
    have row : x (i+t) (d+1) = x (j+t) (d+1) := by
      rw [h, h (j+t), curr.2, Nat.add_assoc, Nat.add_assoc j t, next]
    exact ⟨row, by simp only [drive, row, curr.1]⟩

theorem earlyBound {x : Rows} {east : Nat → Bool} (h : rule x east)
    {H : Nat} (black : ∀ t, x t (H+t) = true) (white : ∀ t k, H+t < k → x t k = false)
    {i j n : Nat} (lt : i<j)
    (agree : ∀ t, t<n → observe x east (i+t) = observe x east (j+t)) :
    n ≤ H+j := by
  apply Classical.byContradiction
  intro hn
  have h' := reconstruct h agree (H+j) 0 (by omega)
  simp only [Nat.add_zero, black, white i (H+j) (by omega)] at h'
  contradiction

/-- Propagation from a single initial edge, with unrestricted eastern input. -/
theorem fromSeed {x : Rows} {east : Nat → Bool} (h : rule x east)
    {H : Nat} (black : x 0 H = true) (white : ∀ k, H < k → x 0 k = false)
    {i j n : Nat} (lt : i<j)
    (agree : ∀ t, t<n → observe x east (i+t) = observe x east (j+t)) :
    n ≤ H+j := by
  have front (t : Nat) : x t (H+t) = true ∧ ∀ k, H+t < k → x t k = false := by
    induction t with
    | zero => exact ⟨black,white⟩
    | succ t ih =>
      constructor
      · have hh := h t (H+t+1)
        rw [drive, ih.2 _ (by omega), ih.1, ih.2 _ (by omega)] at hh
        rw [← Nat.add_assoc]
        cases v : x (t+1) (H+t+1) <;> simp [v] at hh ⊢
      · intro k hk
        have hh := h t k
        have hx : drive x east t k = (x t k || x t (k-1)) := by
          cases k with
          | zero => omega
          | succ d => rfl
        rw [hx, ih.2 k (by omega), ih.2 (k-1) (by omega), ih.2 (k+1) (by omega)] at hh
        cases v : x (t+1) k <;> simp [v] at hh ⊢
  exact earlyBound h (fun t => (front t).1) (fun t => (front t).2) lt agree


end West
end

/-! ## MovingEdge -/

section
/-!
Section 9, the periodic-tail obstruction for a limiting prehistory.

At depth t into the past, index j denotes the site j-2t relative to
that row's left edge. Only j >= 0 is needed. The Lean theorem takes the
edge, marker, and backward evolution as hypotheses. The extraction of
the limiting prehistory and the moving-edge marker theorem are separate.
-/

namespace MovingEdge
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev Row := Nat → Bool
abbrev Reg := Bool × Bool
def pair (x : Row) (j : Nat) : Reg := (x j, x (j+1))

def Step (y x : Row) : Prop :=
  ∀ j, x j = xor (y j) (x (j+1) || x (j+2))

def Period (y : Row) (D p : Nat) : Prop :=
  ∀ j, D ≤ j → y j = y (j+p)

def Marker (y : Row) (D : Nat) : Prop :=
  ∃ j, D ≤ j ∧ y j = false ∧ y (j+1) = true ∧ y (j+2) = false

private theorem collide : ∀ a b c d e : Reg,
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by
  simp only [Reg, Prod.forall]
  decide +kernel

private theorem down (g : Nat → Reg)
    (h : ∀ i j, g (i+1) = g (j+1) → g i = g j)
    (i d : Nat) (eq : g i = g (i+d)) :
    ∀ j, j ≤ i → g j = g (j+d) := by
  induction i with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    exact this.symm ▸ eq
  | succ i ih =>
    intro j hj
    by_cases he : j = i+1
    · exact he.symm ▸ eq
    · apply ih _ j (by omega)
      apply h
      rwa [show i+1+d=i+d+1 by omega] at eq

private theorem chain (g : Nat → Reg)
    (h : ∀ i j, g (i+1) = g (j+1) → g i = g j)
    (i d : Nat) (eq : g i = g (i+d)) (m : Nat) (hm : m*d ≤ i+d) :
    g 0 = g (m*d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hm ⊢
    exact (ih (by omega)).trans (down g h i d eq (m*d) (by omega))

private theorem fourStates (g : Nat → Reg)
    (h : ∀ i j, g (i+1) = g (j+1) → g i = g j) : g 0 = g 12 := by
  rcases collide (g 12) (g 13) (g 14) (g 15) (g 16) with a|a|a|a|a|a|a|a|a|a
  · exact chain g h 12 1 a 12 (by decide)
  · exact chain g h 12 2 a 6 (by decide)
  · exact chain g h 12 3 a 4 (by decide)
  · exact chain g h 12 4 a 3 (by decide)
  · exact chain g h 13 1 a 12 (by decide)
  · exact chain g h 13 2 a 6 (by decide)
  · exact chain g h 13 3 a 4 (by decide)
  · exact chain g h 14 1 a 12 (by decide)
  · exact chain g h 14 2 a 6 (by decide)
  · exact chain g h 15 1 a 12 (by decide)

variable {y x : Row} {D p : Nat}

private theorem recover (hx : Step y x) (i j n : Nat)
    (same : ∀ k, y (i+k) = y (j+k))
    (later : pair x (i+n) = pair x (j+n)) : pair x i = pair x j := by
  induction n with
  | zero => exact later
  | succ n ih =>
    apply ih
    have h1 := (Prod.mk.inj later).1
    have h2 := (Prod.mk.inj later).2
    change x (i+n+1) = x (j+n+1) at h1
    change x (i+n+2) = x (j+n+2) at h2
    unfold pair
    rw [hx (i+n), hx (j+n), same n, h1, h2]

private theorem repeatAt (hp : Period y D p) (i : Nat) (hi : D ≤ i) (k : Nat) :
    y (i+k*p) = y i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← hp (i+k*p) (by omega), ih]

/-- A period of the child can be multiplied by 12 to work for any parent. -/
theorem pullPeriod (hx : Step y x) (hp : Period y D p) : Period x D (12*p) := by
  intro j hj
  let g := fun (k : Nat) => pair x (j+k*p)
  have h (a b : Nat) (eq : g (a+1) = g (b+1)) : g a = g b := by
    apply recover hx (j+a*p) (j+b*p) p
    · intro k
      rw [Nat.add_right_comm j (a*p) k, Nat.add_right_comm j (b*p) k,
        repeatAt hp (j+k) (by omega) a, repeatAt hp (j+k) (by omega) b]
    · simpa only [g, Nat.succ_mul, Nat.add_assoc] using eq
  have he := congrArg Prod.fst (fourStates g h)
  simpa only [g, pair, Nat.zero_mul, Nat.add_zero] using he

private theorem reset (hx : Step y x) (i : Nat)
    (z : y (i+1) = false) (o : y (i+2) = true) (w : y (i+3) = false) :
    pair x i = (!y i, true) := by
  unfold pair
  rw [hx i, hx (i+1), hx (i+2), hx (i+3), z, o, w]
  cases y i <;> cases x (i+4) <;> cases x (i+5) <;> rfl

/-- The periodic part contains 010, so the period is inherited unchanged. -/
theorem lock (hx : Step y x) (hp : Period y D p) (pos : 0<p) (mark : Marker y D) :
    Period x D p := by
  intro i hi
  obtain ⟨b,hb,z,o,w⟩ := mark
  let a := b+(i+1)*p-1
  have mul := Nat.le_mul_of_pos_right (i+1) pos
  have ha : i ≤ a := by
    unfold a
    omega
  have hz : y (a+1) = false := by
    rw [show a+1=b+(i+1)*p by unfold a; omega, repeatAt hp b hb, z]
  have ho : y (a+2) = true := by
    rw [show a+2=b+1+(i+1)*p by unfold a; omega, repeatAt hp (b+1) (by omega), o]
  have hw : y (a+3) = false := by
    rw [show a+3=b+2+(i+1)*p by unfold a; omega, repeatAt hp (b+2) (by omega), w]
  have later : pair x a = pair x (a+p) := by
    rw [reset hx a hz ho hw, reset hx (a+p), hp a (by omega)]
    · rw [Nat.add_right_comm, ← hp (a+1) (by omega), hz]
    · rw [Nat.add_right_comm, ← hp (a+2) (by omega), ho]
    · rw [Nat.add_right_comm, ← hp (a+3) (by omega), hw]
  have aux : pair x i = pair x (i+p) := by
    apply recover hx i (i+p) (a-i)
    · intro k
      rw [Nat.add_right_comm i p k]
      exact hp _ (by omega)
    · rw [show i+(a-i)=a by omega, show i+p+(a-i)=a+p by omega, later]
  exact (Prod.mk.inj aux).1

/-- No ultimately periodic row has a prehistory with a moving left edge
and the isolated black cell in every row. -/
theorem noPeriodicTail (X : Nat → Row)
    (step : ∀ t, Step (X t) (X (t+1)))
    (black : ∀ t, X t (2*t) = true)
    (white : ∀ t j, j < 2*t → X t j = false)
    (mark : ∀ t, Marker (X t) (2*t))
    (D p : Nat) (pos : 0<p) (per : Period (X 0) D p) : False := by
  have any (t : Nat) : ∃ q, 0 < q ∧ Period (X t) D q := by
    induction t with
    | zero => exact ⟨p,pos,per⟩
    | succ t ih =>
      obtain ⟨q,hq,h⟩ := ih
      exact ⟨12*q, by omega, pullPeriod (step t) h⟩
  obtain ⟨q,hq,h⟩ := any D
  have stable (k : Nat) : Period (X (D+k)) D q := by
    induction k with
    | zero => exact h
    | succ k ih =>
      obtain ⟨b,hb,m⟩ := mark (D+k)
      exact lock (step (D+k)) ih hq ⟨b,by omega,m⟩
  have bad := stable q (2*(D+q)-q) (by omega)
  rw [white (D+q) _ (by omega), Nat.sub_add_cancel (by omega), black] at bad
  contradiction

/-- If a temporal match has deficit h+a₀, every spatial offset from
H+h+a₀+1 to just before the lag lies west of the earlier left edge. -/
theorem interval {X : Nat → Row} {H t u n h a₀ : Nat}
    (white : ∀ i d, H+i < d → X i d = false)
    (rows : ∀ d, d<n → X u d = X t d)
    (deficit : t=n+h+a₀) (j : Nat) (lo : H+h+a₀+1 ≤ j) (hi : j+u<t) :
    X t (H+t-j) = false := by
  rw [← rows _ (by omega)]
  exact white _ _ (by omega)

/-- The exact cancellation for two blocks of potentially different lengths. -/
theorem cancellation (a b s g a₀ h : Nat) (ha : a=s+a₀) (hb : b=2*g) (hg : g≤s) :
    let u := h+s-g
    let t := h+s+a+b-g
    let n := g+2*s
    t = n+h+a₀ ∧ t = u+(a+b) := by
  dsimp
  omega


end MovingEdge
end

/-! ## Diagonal -/

section
namespace Five

def Often (P : Nat → Prop) := ∀ N, ∃ i, N ≤ i ∧ P i

theorem thin {P : Nat → Prop} (h : Often P) (f : Nat → Bool) :
    ∃ Q, Often Q ∧ (∀ i, Q i → P i) ∧ ∀ i j, Q i → Q j → f i = f j := by
  by_cases a : Often (fun i => P i ∧ f i = true)
  · exact ⟨_, a, fun _ v => v.1, fun _ _ v w => v.2.trans w.2.symm⟩
  · unfold Often at a
    simp only [Classical.not_forall, not_exists, not_and] at a
    obtain ⟨n, hn⟩ := a
    refine ⟨fun i => n ≤ i ∧ P i, ?_, fun _ v => v.2, ?_⟩
    · intro m
      obtain ⟨i, hi, p⟩ := h (m+n)
      exact ⟨i, by omega, by omega, p⟩
    · intro i j v w
      have := hn i v.1 v.2
      have := hn j w.1 w.2
      cases e : f i <;> cases d : f j <;> simp_all

theorem thinMany {P : Nat → Prop} (h : Often P)
    (F : Nat → Nat → Nat → Bool) (n m : Nat) :
    ∃ Q, Often Q ∧ (∀ i, Q i → P i) ∧
      ∀ i j, Q i → Q j → ∀ a b, a < n → b < m → F i a b = F j a b := by
  induction n with
  | zero => exact ⟨_,h,fun _ v => v,fun _ _ _ _ _ _ ha => by omega⟩
  | succ n ih =>
    obtain ⟨Q, hq, sub, eq⟩ := ih
    suffices ∀ l, ∃ R, Often R ∧ (∀ i, R i → Q i) ∧
        ∀ i j, R i → R j → ∀ b, b < l → F i n b = F j n b by
      obtain ⟨R,hr,s,e⟩ := this m
      refine ⟨_,hr,fun i v => sub i (s i v),?_⟩
      intro i j v w a b ha hb
      by_cases han : a = n
      · subst a; exact e i j v w b hb
      · exact eq i j (s i v) (s j w) a b (by omega) hb
    intro l
    induction l with
    | zero => exact ⟨_,hq, fun _ v => v, fun _ _ _ _ _ hb => by omega⟩
    | succ l ih =>
      obtain ⟨R,hr,s,e⟩ := ih
      obtain ⟨S,hs,u,v⟩ := thin hr (fun i => F i n l)
      refine ⟨_,hs,fun i w => s i (u i w),?_⟩
      intro i j hi hj b hb
      by_cases hbl : b = l
      · subst b; exact v i j hi hj
      · exact e i j (u i hi) (u j hj) b (by omega)

/-- A pointwise limit with simultaneous agreement on any prescribed square. -/
theorem diagonal (F : Nat → Nat → Nat → Bool) :
    ∃ Y : Nat → Nat → Bool, ∀ n, ∃ i, n ≤ i ∧
      ∀ a b, a ≤ n → b ≤ n → F i a b = Y a b := by
  let T := {P : Nat → Prop // Often P}
  have step (P : T) (n : Nat) := thinMany P.property F (n+1) (n+1)
  let next := fun (n : Nat) (P : T) =>
    (⟨_,(step P n).choose_spec.1⟩ : T)
  let S : Nat → T := Nat.rec (motive := fun _ => T)
    ⟨fun _ => True,fun n => ⟨n, Nat.le_refl _, trivial⟩⟩ next
  have sub (n m : Nat) (h : n ≤ m) (i : Nat) (hi : (S m).val i) : (S n).val i := by
    induction m with
    | zero =>
      obtain rfl : n = 0 := by omega
      exact hi
    | succ m ih =>
      by_cases e : n = m+1
      · subst n; exact hi
      · exact ih (by omega) ((step (S m) m).choose_spec.2.1 i hi)
  let pick := fun n => ((S (n+1)).property n).choose
  refine ⟨fun a b => F (pick (max a b)) a b, fun n => ⟨pick n,
    ((S (n+1)).property n).choose_spec.1, ?_⟩⟩
  intro a b ha hb
  let k := max a b
  exact (step (S k) k).choose_spec.2.2 _ _
    (sub (k+1) (n+1) (by unfold k; omega) _ (((S (n+1)).property n).choose_spec.2))
    (((S (k+1)).property k).choose_spec.2) a b (by unfold k; omega) (by unfold k; omega)
end Five
end

/-! ## Lag -/

section
namespace Five
open MovingEdge
set_option maxHeartbeats 1500000

/-- A finite vertical sample with a deterministic predecessor is periodic on the ray.
Take a limit of translates so that a single distance between equal samples works
arbitrarily far along the original ray. -/
theorem backwardPeriodic (C : Nat → Nat → Bool) (p D : Nat)
    (back : ∀ i j, D ≤ i → D ≤ j →
      (∀ a b, a < 2 → b ≤ p → C (i+1+a) b = C (j+1+a) b) →
      ∀ b, b ≤ p → C i b = C j b) :
    ∃ d, 0 < d ∧ ∀ i, D ≤ i → C i 0 = C (i+d) 0 := by
  obtain ⟨Y,lim⟩ := diagonal (fun n a b => C (n+a) b)
  obtain ⟨Q,inf,_,eq⟩ := thinMany (P := fun _ => True)
    (fun n => ⟨n, Nat.le_refl _, trivial⟩) (fun i a b => Y (i+a) b) 2 (p+1)
  obtain ⟨r,_,hr⟩ := inf 0
  obtain ⟨s,hs,hq⟩ := inf (r+1)
  let d := s-r
  have down (u i : Nat) (h : i ≤ u) (l : D ≤ i)
      (agree : ∀ a b, a < 2 → b ≤ p → C (u+a) b = C (u+d+a) b) :
      C i 0 = C (i+d) 0 := by
    induction u with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact agree 0 0 (by omega) (by omega)
    | succ u ih =>
      by_cases he : i = u+1
      · subst i; exact agree 0 0 (by omega) (by omega)
      apply ih (by omega)
      intro a b ha hb
      have prev := back u (u+d) (by omega) (by omega)
        (by rw [Nat.add_right_comm u d]; exact agree)
      rcases (by omega : a = 0 ∨ a = 1) with rfl|rfl
      · exact prev b hb
      · rw [Nat.add_right_comm u d]; exact agree 0 b (by omega) hb
  refine ⟨d,by unfold d; omega,?_⟩
  intro i hi
  obtain ⟨n,hn,e⟩ := lim (s+i+p+2)
  apply down (n+r) i (by omega) hi
  intro a b ha hb
  have h := (e (r+a) b (by omega) (by omega)).trans
    ((eq r s hr hq a b ha (by omega)).trans (e (s+a) b (by omega) (by omega)).symm)
  rw [Nat.add_assoc, show n+r+d+a=n+(s+a) by unfold d; omega]
  exact h

theorem fixedLag (Y : Nat → Row) (step : ∀ t, Step (Y t) (Y (t+1)))
    (p D : Nat) (hp : 0 < p)
    (loop : ∀ j, D ≤ j → Y p (j+p) = Y 0 j) :
    ∃ d, 0 < d ∧ Period (Y 0) D d := by
  let C := fun i t : Nat => Y t (i+t)
  suffices ∃ d, 0 < d ∧ ∀ i, D ≤ i → C i 0 = C (i+d) 0 from this
  apply backwardPeriodic C p D
  intro i j hi hj eq
  have calcC (z k : Nat) : C z (k+1) = xor (C (z+1) k) (C (z+1) (k+1) || C (z+2) (k+1)) := by
    unfold C
    rw [step k (z+(k+1)), show z+(k+1)=z+1+k by omega,
      show z+1+k+1=z+1+(k+1) by omega,show z+1+k+2=z+2+(k+1) by omega]
  have pos (k : Nat) (hk : k+1 ≤ p) : C i (k+1) = C j (k+1) := by
    rw [calcC i, calcC j, eq 0 k (by omega) (by omega),
      eq 0 (k+1) (by omega) hk, eq 1 (k+1) (by omega) hk]
  rintro (_|b) hb
  · have h : C i p = C j p := by
      simpa only [Nat.sub_add_cancel hp] using pos (p-1) (by omega)
    exact (loop i hi).symm.trans (h.trans (loop j hj))
  · exact pos b hb
end Five
end

/-! ## Delay -/

section
namespace Five
open MovingEdge
set_option maxHeartbeats 1600000
def Mask (x : Int → Bool) (i : Int) (t : Nat) :=
  (evol x t i, evol x t i || evol x t (i+1))
def Pair (x : Int → Bool) (i : Int) (t : Nat) :=
  (evol x t i, evol x t (i+1))

def Same {α : Type} (x : Nat → α) (u v n : Nat) :=
  ∀ k, k < n → x (u+k) = x (v+k)

def Delayed {α : Type} (x : Nat → α) : Prop :=
  ∀ K : Nat, ∃ N : Nat, ∀ n u v : Nat, N ≤ n → u < v → Same x u v n → n+K ≤ v

theorem west (x : Int → Bool) (i : Int) {u v n : Nat} (eq : Same (Mask x i) u v n)
    (j : Int) (lo : i < j + (n:Int)) (hi : j ≤ i) :
    evol x u j = evol x v j := by
  let w := fun t d : Nat => evol x t (i - (d : Int))
  let e := fun t => evol x t (i+1)
  have step : West.rule w e := by
    intro t d
    have id (a b c : Bool) : a = xor (rule a b c) (b || c) := by
      cases a <;> cases b <;> cases c <;> rfl
    have h := id (evol x t (i - (d : Int) - 1)) (evol x t (i - (d : Int)))
      (evol x t (i - (d : Int) + 1))
    change _ = xor (evol x (t+1) (i-(d:Int))) _ at h
    unfold w e
    rw [show i - ((d+1:Nat):Int) = i - (d:Int) - 1 by omega]
    cases d with
    | zero => simpa [West.drive] using h
    | succ d =>
      rw [show i - ((d+1:Nat):Int) + 1 = i - (d:Int) by omega] at h
      exact h
  have h : ∀ k, k < n → West.observe w e (u+k) = West.observe w e (v+k) := by
    intro k hk
    simpa [West.observe,w,e,West.drive,Mask] using eq k hk
  have r := West.reconstruct step h (i-j).toNat 0 (by omega)
  unfold w at r
  rwa [show i - ((i-j).toNat:Int) = j by omega] at r

/-- After alignment of all rows at the most recent left edge,
a time lag p corresponds to a displacement p in the Y coordinates. -/
def past (x : Int → Bool) (b : Int) (t k j : Nat) :=
  evol x (t-k) (b - (t:Int) - (k:Int) + (j:Int))

theorem limitRows {x : Int → Bool} {b : Int} (hb : x b = true)
    (hz : ∀ j < b, x j = false) (v : Nat → Nat) (hv : ∀ m, m ≤ v m)
    (Y : Nat → Row)
    (lim : ∀ n, ∃ m, n ≤ m ∧ ∀ k j, k ≤ n → j ≤ n → past x b (v m) k j = Y k j) :
    (∀ k, Step (Y k) (Y (k+1))) ∧
    (∀ D p, 0 < p → Period (Y 0) D p → False) := by
  have step (k : Nat) : Step (Y k) (Y (k+1)) := by
    intro j
    obtain ⟨m,hm,h⟩ := lim (k+j+3)
    have tv := hv m
    rw [← h _ _ (by omega) (by omega), ← h k j (by omega) (by omega),
      ← h (k+1) (j+1) (by omega) (by omega), ← h (k+1) (j+2) (by omega) (by omega)]
    unfold past
    let z := b - (v m:Int) - (k:Int) + (j:Int)
    rw [show v m - k = v m - (k+1)+1 by omega, evol,
      show b - (v m:Int) - ((k+1:Nat):Int) + (j:Int) = z-1 by unfold z; omega,
      show b - (v m:Int) - ((k+1:Nat):Int) + ((j+1:Nat):Int) = z by unfold z; omega,
      show b - (v m:Int) - ((k+1:Nat):Int) + ((j+2:Nat):Int) = z+1 by unfold z; omega]
    have hxor (a c d : Bool) : a = xor (rule a c d) (c || d) := by
      cases a <;> cases c <;> cases d <;> rfl
    exact hxor _ _ _
  refine ⟨step,noPeriodicTail Y step ?_ ?_ ?_⟩
  · intro k
    obtain ⟨m,hm,h⟩ := lim (2*k)
    have tv := hv m
    rw [← h k (2*k) (by omega) (by omega)]
    unfold past
    rw [show b-(v m:Int)-(k:Int)+((2*k:Nat):Int) = b-((v m-k:Nat):Int) by omega]
    exact evol_left_edge x b hb hz _
  · intro k j hj
    obtain ⟨m,hm,h⟩ := lim (2*k)
    have tv := hv m
    rw [← h k j (by omega) (by omega)]
    exact evol_left_zero x b hz _ _ (by omega)
  · intro k
    obtain ⟨m,hm,h⟩ := lim (2*k+26)
    have tv := hv m
    have marker := Strip.mark x b hb hz (v m-k-26)
    rw [Nat.sub_add_cancel (show 26≤v m-k by omega)] at marker
    obtain ⟨j,hj,hj',a,c,d⟩ := marker
    let r := 2*k+j-1
    refine ⟨r,by unfold r; omega,?_⟩
    unfold r
    rw [← h k _ (by omega) (by omega), ← h k _ (by omega) (by omega),
        ← h k _ (by omega) (by omega)]
    unfold past
    refine ⟨?_,?_,?_⟩
    · exact (congrArg (evol x (v m-k)) (by omega : _ = b-((v m-k:Nat):Int)+j-1)).trans a
    · exact (congrArg (evol x (v m-k)) (by omega : _ = b-((v m-k:Nat):Int)+j)).trans c
    · exact (congrArg (evol x (v m-k)) (by omega : _ = b-((v m-k:Nat):Int)+j+1)).trans d

/-- A fixed offset from the edge cannot see arbitrarily long white intervals,
and none of the finitely many smaller lags can recur on the entire ray. -/
theorem maskDelay {x : Int → Bool} {b : Int} (hb : x b = true)
    (hz : ∀ j < b, x j = false) (i : Int) : Delayed (Mask x i) := by
  intro K
  apply Classical.byContradiction
  intro bad
  simp only [not_exists, not_imp, Classical.not_forall] at bad
  let u := fun m => (bad m).choose_spec.choose
  let n := fun m => (bad m).choose
  let v := fun m => (bad m).choose_spec.choose_spec.choose
  have spec (m : Nat) : m ≤ n m ∧ u m < v m ∧ Same (Mask x i) (u m) (v m) (n m) ∧
      ¬ n m + K ≤ v m := by
    obtain ⟨a,c,d,e⟩ := (bad m).choose_spec.choose_spec.choose_spec
    exact ⟨a,c,d,e⟩
  let D := (i-b).toNat+K+1
  have bound (m : Nat) : n m ≤ v m + (i-b).toNat + (b-i).toNat + 1 := by
    obtain ⟨_,lt,eq,_⟩ := spec m
    by_cases h : b - (v m : Int) ≤ i
    · by_cases hh : i < b - (v m:Int) + (n m:Int)
      · have e := west x i eq _ hh h
        rw [evol_left_edge x b hb hz, evol_left_zero x b hz _ _ (by omega)] at e
        contradiction
      · omega
    · let t := (b-i).toNat
      by_cases hlt : t < n m
      · have e := eq (t - v m) (by omega)
        have hh := (Prod.mk.inj e).1
        change evol x (u m + (t-v m)) i = evol x (v m + (t-v m)) i at hh
        have ht : t = (b-i).toNat := rfl
        have L := evol_left_edge x b hb hz (v m + (t-v m))
        rw [show b - ((v m + (t-v m):Nat):Int) = i by omega] at L
        rw [L, evol_left_zero x b hz _ _ (by omega)] at hh
        contradiction
      · unfold t at *; omega
  let off := (i-b).toNat + (b-i).toNat + 1
  let w := fun m => v (m+off)
  have large (m : Nat) : m ≤ w m := by
    have := bound (m+off)
    have := (spec (m+off)).1
    unfold w off at *
    omega
  obtain ⟨Y,lim⟩ := diagonal (fun m => past x b (w m))
  obtain ⟨step,nonper⟩ := limitRows hb hz w large Y lim
  have blk : ∃ j, D ≤ j ∧ Y 0 j = true := by
    apply Classical.byContradiction
    intro h
    simp only [not_exists, not_and] at h
    apply nonper D 1 (by omega)
    intro j hj
    have a := h j hj
    have c := h (j+1) (by omega)
    cases e : Y 0 j <;> cases f : Y 0 (j+1) <;> simp_all only [Bool.false_eq_true,not_true_eq_false,not_false_eq_true]
  obtain ⟨J,hJ,black⟩ := blk
  have fail (p : Nat) (hp : 0 < p) : ∃ j, D ≤ j ∧ Y p (j+p) ≠ Y 0 j := by
    apply Classical.byContradiction
    intro h
    simp only [not_exists, not_and, Classical.not_not] at h
    obtain ⟨d,hd,per⟩ := fixedLag Y step p D hp h
    exact nonper D d hd per
  have finit (r : Nat) : ∃ B : Nat, ∀ p, 0 < p → p ≤ r →
      ∃ j, D ≤ j ∧ j+p ≤ B ∧ Y p (j+p) ≠ Y 0 j := by
    induction r with
    | zero => exact ⟨0,fun _ _ _ => by omega⟩
    | succ r ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨j,hj,e⟩ := fail (r+1) (by omega)
      refine ⟨B+j+r+1,?_⟩
      intro p hp hr
      by_cases he : p = r+1
      · subst p; exact ⟨j,hj,by omega,e⟩
      obtain ⟨k,hk,l,t⟩ := hB p hp (by omega)
      exact ⟨k,hk,by omega,t⟩
  obtain ⟨B,hB⟩ := finit J
  let L := B+J+off
  obtain ⟨m,hm,lim'⟩ := lim L
  obtain ⟨_,lt,eq,ub⟩ := spec (m+off)
  have hw : v (m+off) = w m := rfl
  have hv := large m
  have lower (j : Nat) (hj : D ≤ j) (jl : j ≤ B+J) :
      evol x (u (m+off)) (b-(w m:Int)+(j:Int)) = Y 0 j := by
    rw [← lim' 0 j (by omega) (by unfold L; omega)]
    simp only [past,Nat.sub_zero,Int.ofNat_zero,Int.sub_zero]
    rw [← hw]
    apply west x i eq
    · unfold D at hj; omega
    · unfold L off at hm; omega
  let p := w m - u (m+off)
  have small : p ≤ J := by
    by_cases h : p ≤ J
    · exact h
    have e := lower J hJ (by omega)
    unfold p at h
    rw [black,evol_left_zero x b hz _ _ (by omega)] at e
    contradiction
  obtain ⟨j,hj,cap,ne⟩ := hB p (by unfold p; omega) small
  apply ne
  rw [← lim' p (j+p) (by unfold L; omega) (by unfold L; omega), ← lower j hj (by omega)]
  unfold past
  rw [show w m - p = u (m+off) by unfold p; omega,
    show b-(w m:Int)-(p:Int)+((j+p:Nat):Int) = b-(w m:Int)+(j:Int) by omega]

theorem pairDelay {x : Int → Bool} {b : Int} (hb : x b = true)
    (hz : ∀ j < b, x j = false) (i : Int) : Delayed (Pair x i) := by
  intro K
  obtain ⟨N,h⟩ := maskDelay hb hz i K
  refine ⟨N,fun n u v hn lt e => h n u v hn lt ?_⟩
  intro k hk
  exact congrArg (fun z : Bool × Bool => (z.1,z.1 || z.2)) (e k hk)

end Five
end
