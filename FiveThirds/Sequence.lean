module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts
set_option maxHeartbeats 3000000
def IsLong (o : Tag) := o = .l ∨ o = .L ∨ o = .v
def NextTo (x : State) (o : Tag) (y : State) :=
  ∀ P : Tag → State → Prop, P o y → Next P x

structure Chain (x : Nat → State) (o : Nat → Tag) : Prop where
  ok : ∀ i, Valid (x i)
  step : ∀ i, NextTo (x i) (o i) (x (i+1))

variable {x : Nat → State} {o : Nat → Tag}

theorem startRelax {a b d w g n m} :
    Walk n m ⟨a,b,d,w,g,.forced⟩ → Walk n m ⟨a,b,d,w,g,.long⟩ := by
  cases n with
  | zero => exact fun h => h
  | succ n =>
    rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    simp only [Next] at h ⊢
    rcases h with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))

theorem Chain.prepend (c : Chain x o) {i n m r}
    (e : filter m (o i) = some r) (h : Walk n r (x (i+1))) :
    Walk (n+1) m (x i) := by
  refine ⟨c.ok i, c.step i (Accept (Walk n) m) ?_⟩
  simp only [Accept, e, h]

theorem Chain.free (c : Chain x o) (i n : Nat) : Walk n .any (x i) := by
  induction n generalizing i with
  | zero => exact c.ok i
  | succ n ih => exact c.prepend (by cases o i <;> rfl) (ih (i+1) : Walk n .any _)

def Locks (o : Nat → Tag) := ∀ i, o i = .L → o (i+1) ≠ .L
def NoPair (o : Nat → Tag) := ∀ i, o i = .v → o (i+1) ≠ .l

def mode (both : Bool) (t : Tag) : Mode :=
  if both then match t with
    | .v => .banBothV
    | .L => .banBothL
    | _ => .banBoth
  else if t == .L then .banL else .ban

theorem Chain.follow (c : Chain x o) (k : Nat) (both : Bool)
    (a : ∀ i, k ≤ i → o i = .L → o (i+1) ≠ .L)
    (b : both = true → ∀ i, k ≤ i → o i = .v → o (i+1) ≠ .l)
    (i n : Nat) (h : k ≤ i) :
    Walk n (mode both (o i)) (x (i+1)) := by
  induction n generalizing i with
  | zero => exact c.ok _
  | succ n ih =>
    apply c.prepend _ (ih (i+1) (by omega))
    have ha := a i h
    have hb : both = true → o i = .v → o (i+1) ≠ .l := fun e => b e i h
    revert ha hb
    generalize o i = t, o (i+1) = nextTag
    cases both <;> cases t <;> cases nextTag <;> decide

end Five.Cuts
