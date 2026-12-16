module

public import FiveThirds.Sequence
public import FiveThirds.Cutone0
public import FiveThirds.Cutone1
public import FiveThirds.Cuttwo0
public import FiveThirds.Cuttwo1
public import FiveThirds.Cutthree0
public import FiveThirds.ProofThree
public import FiveThirds.Position

@[expose] public section

/-! ## Force -/

section
namespace Five.Cuts
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false
theorem one (s : State) (h : Walk 5 .one s) : False := by
  obtain ⟨a,b,d,w,g,first⟩ := s
  cases first with
  | short => exact one0 a b d g w h
  | long => exact one1 a b d g w h
  | forced => exact one1 a b d g w (startRelax h)

theorem two (s : State) (h : Walk 7 .two s) : False := by
  obtain ⟨a,b,d,w,g,first⟩ := s
  cases first with
  | short => exact two0 a b d g w h
  | long => exact two1 a b d g w h
  | forced => exact two1 a b d g w (startRelax h)

theorem three (s : State) (h : Walk 11 .three s) : False := by
  obtain ⟨a,b,d,w,g,first⟩ := s
  cases first with
  | short => exact three0 a b d g w h
  | long => exact three1 a b d g w h
  | forced => exact three1 a b d g w (startRelax h)

variable {x : Nat → State} {o : Nat → Tag}

theorem Chain.propagateL (c : Chain x o) (i : Nat)
    (f : o i = .L) (g : o (i+1) = .L) : o (i+2) = .L := by
  apply Classical.byContradiction
  intro h
  apply one (x i)
  apply c.prepend (r := .oneL) (by rw [f]; rfl)
  apply c.prepend (r := .oneLL) (by rw [g]; rfl)
  apply c.prepend (r := .any) _ (c.free _ 2)
  revert h
  change o (i+2) ≠ .L → filter .oneLL (o (i+2)) = some .any
  generalize o (i+2) = a
  cases a <;> decide

theorem Chain.propagateVL (c : Chain x o) (i : Nat)
    (lock : ∀ j, i ≤ j → o j = .L → o (j+1) ≠ .L)
    (f : o i = .v) (g : o (i+1) = .l) :
    o (i+2) = .v ∧ o (i+3) = .l := by
  apply Classical.byContradiction
  intro h
  apply two (x i)
  apply c.prepend (r := .twoV) (by rw [f]; rfl)
  apply c.prepend (r := .twoVL) (by rw [g]; rfl)
  let mid := fun t : Tag => if t == .v then Mode.twoVLV else mode false t
  apply c.prepend (r := mid (o (i+2))) (by change filter .twoVL (o (i+2)) = _; cases o (i+2) <;> rfl)
  apply c.prepend _ (c.follow i false lock (by simp) (i+3) 3 (by omega))
  have a := lock (i+2) (by omega)
  revert a h
  change _ → _ → filter (mid (o (i+2))) (o (i+3)) = some (mode false (o (i+3)))
  generalize o (i+2) = u, o (i+3) = v
  unfold mid
  cases u <;> cases v <;> decide

theorem Chain.hit (c : Chain x o) {i : Nat} (l : IsLong (o i))
    (lock : ∀ j, i ≤ j → o j = .L → o (j+1) ≠ .L) :
    ∃ j, i ≤ j ∧ o j = .v ∧ o (j+1) = .l := by
  apply Classical.byContradiction
  intro h
  apply three (x i)
  apply c.prepend _ (c.follow i true lock (fun _ j hj a b => h ⟨j,hj,a,b⟩) i 10 (by omega))
  rcases l with e|e|e <;> rw [e] <;> rfl

/-- In a v,l,v triple the intermediate l must append the old long
gap. In particular the new remainder is exactly half the new b. -/
theorem Chain.cycle (c : Chain x o) {i : Nat}
    (p : o i = .v) (q : o (i+1) = .l) (r : o (i+2) = .v) :
    2*(x (i+2)).g = (x (i+2)).b ∧
    (x (i+2)).w = (x i).w + (x i).g + (x i).a ∧
    (x (i+2)).b = 2*((x i).a + (x i).b) := by
  have fromV (s t : State) (h : NextTo s .v t) :
      s.first ≠ .short ∧ t.first ≠ .short ∧
      t.a = s.b ∧ t.b = s.a+s.b+s.a ∧ t.w = s.w+s.g+s.a ∧ t.g = s.a := by
    have e := h (fun o y => o = .v ∧ y = t) ⟨rfl,rfl⟩
    obtain ⟨a,b,d,w,g,f⟩ := s
    cases f <;> simp [Next] at e <;> grind
  have froml (s t : State) (h : NextTo s .l t) (hs : s.first ≠ .short)
      (ht : t.first ≠ .short) :
      t.b = s.a+s.b ∧ t.g = s.g+s.a ∧ t.w = s.w := by
    have e := h (fun o y => o = .l ∧ y = t) ⟨rfl,rfl⟩
    obtain ⟨a,b,d,w,g,f⟩ := s
    cases f <;> simp [Next] at e hs <;> grind
  have s := c.step i
  have t := c.step (i+1)
  have u := c.step (i+2)
  rw [p] at s
  rw [q] at t
  rw [r] at u
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := fromV _ _ s
  obtain ⟨h6,h7,h8⟩ := froml _ _ t h1 (fromV _ _ u).1
  simp only [show i+1+1 = i+2 by rfl] at h6 h7 h8
  omega
end Five.Cuts
end

/-! ## Finish -/

section
namespace Five.Cuts

variable {x : Nat → State} {o : Nat → Tag}

/-- The two diverging margins and the cost after a stationary long step.
Multiplicities really are integral in a word, so the stronger discrete bound
is available in the stationary case. -/
structure Margins (x : Nat → State) (o : Nat → Tag) : Prop where
  excess : ∀ K : Nat, ∃ N, ∀ i, N ≤ i → (x i).b + K ≤ 2*(x i).w
  big : ∀ i, o i = .L → o (i+1) = .L →
    let s := x (i+1)
    let t := x (i+2)
    s.w + t.d = t.w + s.d ∧ ∃ L, (L=s.a ∨ 2*s.a ≤ L) ∧
      t.a=s.b ∧ t.b=s.a+s.b+L ∧ t.d=s.d+L ∧
      (3*(s.d+L)<2*s.b ∨ 5*s.d+L<2*(s.a+s.b))

theorem validFields {s : State} (h : Valid s) :
    0 < s.a ∧ s.a < s.b ∧ s.d ≤ s.w ∧ s.w < s.b ∧
    s.b < 2*s.w ∧ 0 < s.g ∧ s.g ≤ s.b ∧ s.g < s.w+s.a := by
  obtain ⟨a,b,d,w,g,f⟩ := s
  cases f <;> simp only [Valid] at h ⊢ <;> omega

theorem transition {s t : State} {z : Tag} (h : NextTo s z t) :
    s.a+s.b ≤ t.b ∧ (¬ IsLong z → s.a = t.a) := by
  have r := h (fun o y => o=z ∧ y=t) ⟨rfl,rfl⟩
  obtain ⟨a,b,d,w,g,f⟩ := s
  cases f <;> simp only [Next] at r <;> unfold IsLong <;> grind

theorem noShort {s t : State} {z : Tag} (v : Valid s) (u : Valid t)
    (h : NextTo s z t) (g : s.b + 8*s.a ≤ 2*s.w) (r : 8*s.a ≤ s.b)
    (short : ¬ IsLong z) : s.w = t.w := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := validFields v
  obtain ⟨_,_,_,_,_,_,_,_⟩ := validFields u
  have e := h (fun o y => o=z ∧ y=t) ⟨rfl,rfl⟩
  obtain ⟨a,b,d,w,l,f⟩ := s
  unfold IsLong at short
  cases f <;> simp only [Next] at e <;> grind

theorem Chain.growth (c : Chain x o) (i : Nat) : i ≤ (x i).b := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := (transition (c.step i)).1
    have := (validFields (c.ok i)).1
    omega

theorem Chain.longOften (c : Chain x o) (m : Margins x o) (N : Nat) :
    ∃ i, N ≤ i ∧ IsLong (o i) := by
  apply Classical.byContradiction
  intro h
  simp only [not_exists,not_and] at h
  have a (k : Nat) : (x (N+k)).a = (x N).a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, ← (transition (c.step (N+k))).2 (h _ (by omega)),ih]
  obtain ⟨M,e⟩ := m.excess (8*(x N).a)
  let T := M + 8*(x N).a
  have w (k : Nat) : (x (N+(T+k))).w = (x (N+T)).w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i := N+(T+k)
      have ai : (x i).a = (x N).a := a _
      have hi : M ≤ i ∧ 8*(x N).a ≤ i := by unfold i T; omega
      have ee := e i hi.1
      have b := c.growth i
      have u := noShort (c.ok i) (c.ok _) (c.step i) (by omega) (by omega) (h i (by unfold i; omega))
      exact u.symm.trans ih
  let k := 2*(x (N+T)).w
  have g := c.growth (N+(T+k))
  have b := (validFields (c.ok (N+(T+k)))).2.2.2.2.1
  rw [w k] at b
  unfold k at *
  omega


theorem Chain.noLL (c : Chain x o) (m : Margins x o) (i : Nat) (f : o i = .L)
    (g : o (i+1) = .L) : False := by
  have loop (k : Nat) : o (i+k) = .L ∧ o (i+k+1) = .L := by
    induction k with
    | zero => exact ⟨f,g⟩
    | succ k ih => exact ⟨ih.2,c.propagateL _ ih.1 ih.2⟩
  let B := (x (i+1)).w
  have bnd (k : Nat) : (x (i+k+1)).w ≤ (x (i+k+1)).d+B := by
    induction k with
    | zero => exact Nat.le_add_left _ _
    | succ k ih =>
      have h := (m.big _ (loop k).1 (loop k).2).1
      change (x (i+k+2)).w ≤ (x (i+k+2)).d+B
      omega
  obtain ⟨N,hN⟩ := m.excess (2*B)
  have triples (k : Nat) (hk : N ≤ k) :
      let s := x (i+k+1)
      let t := x (i+k+2)
      Sharp.Long s.a s.b s.d t.a t.b t.d := by
    obtain ⟨ha,hb,_⟩ := validFields (c.ok (i+k+1))
    have h := hN (i+k+1) (by omega)
    have b := bnd k
    exact ⟨ha,Nat.le_of_lt hb,by omega,(m.big _ (loop k).1 (loop k).2).2⟩
  exact Sharp.noThree (triples N (by omega)) (triples (N+1) (by omega)) (triples (N+2) (by omega))

theorem impossible {x : Nat → State} {o : Nat → Tag} (c : Chain x o)
    (m : Margins x o) : False := by
  obtain ⟨i,_,h⟩ := c.longOften m 0
  obtain ⟨j,_,hv,hl⟩ := c.hit h (fun k _ => c.noLL m k)
  have cycle (k : Nat) : o (j+2*k) = .v ∧ o (j+2*k+1) = .l := by
    induction k with
    | zero => exact ⟨hv,hl⟩
    | succ k ih =>
      rw [show j+2*(k+1)=j+2*k+2 by omega]
      exact c.propagateVL _ (fun l _ => c.noLL m l) ih.1 ih.2
  have data (k : Nat) := c.cycle (cycle k).1 (cycle k).2
    (by rw [show j+2*k+2=j+2*(k+1) by omega]; exact (cycle (k+1)).1)
  let K := 2*(x (j+2)).w+1
  have bounded (k : Nat) : 2*(x (j+2*k+2)).w < (x (j+2*k+2)).b+K := by
    induction k with
    | zero => unfold K; simp only [Nat.mul_zero,Nat.add_zero]; omega
    | succ k ih =>
      have h := (data k).1
      obtain ⟨_,w,b⟩ := data (k+1)
      rw [show j+2*(k+1)=j+2*k+2 by omega] at w b ⊢
      omega
  obtain ⟨N,hN⟩ := m.excess K
  exact Nat.not_lt_of_ge (hN (j+2*N+2) (by omega)) (bounded N)

end Five.Cuts
end
