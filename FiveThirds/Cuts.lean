module

public import Std

@[expose] public section

/- Exact integer version of the seven regroupings in Section 6 of
T. Cappallo, First repetitions and two sharp thresholds for factor complexity.
The guard g bounds the discarded-window allowance h from above. Costs are
omitted at unchanged simple steps. Larger multiplicities use only t ≥ q.
The match inequalities are strict for sufficiently delayed repetitions. -/
namespace Five.Cuts
inductive Initial where | short | long | forced deriving DecidableEq, Repr
structure State where
  a : Nat
  b : Nat
  d : Nat
  w : Nat
  g : Nat
  first : Initial
inductive Tag where | s | l | S | L | j | u | v deriving DecidableEq, Repr
inductive Mode where | any | one | oneL | oneLL | two | twoV | twoVL | twoVLV | ban | banL | three | banBoth | banBothV | banBothL deriving DecidableEq, Repr

def Valid : State → Prop
  | ⟨a,b,d,w,g,.short⟩ => (0 < a) ∧ (a < b) ∧ (d ≤ w) ∧ (w < b) ∧ (b < 2*w) ∧ (0 < g) ∧ (g ≤ a) ∧ (g < w+a)
  | ⟨a,b,d,w,g,.long⟩ => (0 < a) ∧ (a < b) ∧ (d ≤ w) ∧ (w < b) ∧ (b < 2*w) ∧ (0 < g) ∧ (g ≤ b) ∧ (g < w+a)
  | ⟨a,b,d,w,g,.forced⟩ => (0 < a) ∧ (a < b) ∧ (d ≤ w) ∧ (w < b) ∧ (b < 2*w) ∧ (0 < g) ∧ (g ≤ b) ∧ (g < w+a)

/-- Continuation form of the possible steps. -/
def Next (P : Tag → State → Prop) : State → Prop
  | ⟨a,b,d,w,g,.short⟩ =>
    ((a < w+g) ∧ (b+g < w+a) ∧ (g < w ∨ a+b < w+g) ∧ P .s ⟨a, a+b, d, w, g+b, .long⟩) ∨
    ((a < w+g) ∧ (b+g < w+a) ∧ (g < w ∨ a+b < w+g) ∧ P .l ⟨b, a+b, d, w, g, .long⟩) ∨
    (∃ t : Nat, (b ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (a < w+g) ∧ (b+g < w+a) ∧ (g < w ∨ a+b < w+g) ∧ (a+t < w+g) ∧ P .S ⟨a, a+b+t, d+t, w+t, g+b+t, .long⟩) ∨
    (∃ t : Nat, (a ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (a < w+g) ∧ (b+g < w+a) ∧ (g < w ∨ a+b < w+g) ∧ P .L ⟨b, a+b+t, d+t, w+t, g, .long⟩) ∨
    ((a < w+g) ∧ (g < w) ∧ (b+g < w+a) ∧ (3*w+b+g+2*d < 2*(a+b) ∨ 3*(w+b)+g < 2*b) ∧ P .u ⟨a, a+b+b, d+b, w+g+b, b, .forced⟩) ∨
    ((a < w+g) ∧ (g < w) ∧ (b+g < w+a) ∧ (3*w+b+g+2*d < 2*(a+b) ∨ 3*(w+b)+g < 2*b) ∧ (g+b < w) ∧ P .u ⟨a, a+b+b, d+b, w+g+b, b, .long⟩)
  | ⟨a,b,d,w,g,.long⟩ =>
    ((b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ P .s ⟨a, a+b, d, w, g, .long⟩) ∨
    ((b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ P .l ⟨b, a+b, d, w, g+a, .long⟩) ∨
    ((a+g < w) ∧ P .l ⟨b, a+b, d, w, g, .short⟩) ∨
    (∃ t : Nat, (b ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ P .S ⟨a, a+b+t, d+t, w+t, g, .long⟩) ∨
    (∃ t f : Nat, (b ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (a+g < w) ∧ (g+b ≤ f) ∧ (f ≤ g+t) ∧ (a+f < w+b) ∧ P .S ⟨a, a+b+t, d+t, w+t, f, .long⟩) ∨
    (∃ t : Nat, (a ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ (b+t < w+g) ∧ P .L ⟨b, a+b+t, d+t, w+t, g+a+t, .long⟩) ∨
    (∃ t : Nat, (a ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (a+g < w) ∧ P .L ⟨b, a+b+t, d+t, w+t, g, .short⟩) ∨
    ((a+g < w) ∧ (b < w+g+a) ∧ (3*w+g+2*d < 2*(a+b) ∨ 3*w+g < 2*b) ∧ P .j ⟨a, a+b, d, w+g, b, .long⟩) ∨
    ((b < w+g) ∧ (g < w) ∧ (a+g < w+b) ∧ (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b) ∧ P .v ⟨b, a+b+a, d+a, w+g+a, a, .forced⟩) ∨
    ((b < w+g) ∧ (g < w) ∧ (a+g < w+b) ∧ (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b) ∧ (g+a < w) ∧ P .v ⟨b, a+b+a, d+a, w+g+a, a, .long⟩)
  | ⟨a,b,d,w,g,.forced⟩ =>
    ((b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ P .s ⟨a, a+b, d, w, g, .long⟩) ∨
    ((b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ P .l ⟨b, a+b, d, w, g+a, .long⟩) ∨
    (∃ t : Nat, (b ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ P .S ⟨a, a+b+t, d+t, w+t, g, .long⟩) ∨
    (∃ t : Nat, (a ≤ t) ∧ (3*w+t+2*d < 2*(a+b) ∨ 3*(w+t) < 2*b ∨ 3*(w+t)+2*d < 2*(a+b+g)) ∧ (b < w+g) ∧ (a+g < w+b) ∧ (g < w ∨ a+b < w+g) ∧ (b+t < w+g) ∧ P .L ⟨b, a+b+t, d+t, w+t, g+a+t, .long⟩) ∨
    ((b < w+g) ∧ (g < w) ∧ (a+g < w+b) ∧ (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b) ∧ P .v ⟨b, a+b+a, d+a, w+g+a, a, .forced⟩) ∨
    ((b < w+g) ∧ (g < w) ∧ (a+g < w+b) ∧ (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b) ∧ (g+a < w) ∧ P .v ⟨b, a+b+a, d+a, w+g+a, a, .long⟩)

/-- Deterministic filter for the three forbidden patterns. -/
def filter : Mode → Tag → Option Mode
  | .any, .s => some .any
  | .any, .l => some .any
  | .any, .S => some .any
  | .any, .L => some .any
  | .any, .j => some .any
  | .any, .u => some .any
  | .any, .v => some .any
  | .one, .s => none
  | .one, .l => none
  | .one, .S => none
  | .one, .L => some .oneL
  | .one, .j => none
  | .one, .u => none
  | .one, .v => none
  | .oneL, .s => none
  | .oneL, .l => none
  | .oneL, .S => none
  | .oneL, .L => some .oneLL
  | .oneL, .j => none
  | .oneL, .u => none
  | .oneL, .v => none
  | .oneLL, .s => some .any
  | .oneLL, .l => some .any
  | .oneLL, .S => some .any
  | .oneLL, .L => none
  | .oneLL, .j => some .any
  | .oneLL, .u => some .any
  | .oneLL, .v => some .any
  | .two, .s => none
  | .two, .l => none
  | .two, .S => none
  | .two, .L => none
  | .two, .j => none
  | .two, .u => none
  | .two, .v => some .twoV
  | .twoV, .s => none
  | .twoV, .l => some .twoVL
  | .twoV, .S => none
  | .twoV, .L => none
  | .twoV, .j => none
  | .twoV, .u => none
  | .twoV, .v => none
  | .twoVL, .s => some .ban
  | .twoVL, .l => some .ban
  | .twoVL, .S => some .ban
  | .twoVL, .L => some .banL
  | .twoVL, .j => some .ban
  | .twoVL, .u => some .ban
  | .twoVL, .v => some .twoVLV
  | .twoVLV, .s => some .ban
  | .twoVLV, .l => none
  | .twoVLV, .S => some .ban
  | .twoVLV, .L => some .banL
  | .twoVLV, .j => some .ban
  | .twoVLV, .u => some .ban
  | .twoVLV, .v => some .ban
  | .ban, .s => some .ban
  | .ban, .l => some .ban
  | .ban, .S => some .ban
  | .ban, .L => some .banL
  | .ban, .j => some .ban
  | .ban, .u => some .ban
  | .ban, .v => some .ban
  | .banL, .s => some .ban
  | .banL, .l => some .ban
  | .banL, .S => some .ban
  | .banL, .L => none
  | .banL, .j => some .ban
  | .banL, .u => some .ban
  | .banL, .v => some .ban
  | .three, .s => none
  | .three, .l => some .banBoth
  | .three, .S => none
  | .three, .L => some .banBothL
  | .three, .j => none
  | .three, .u => none
  | .three, .v => some .banBothV
  | .banBoth, .s => some .banBoth
  | .banBoth, .l => some .banBoth
  | .banBoth, .S => some .banBoth
  | .banBoth, .L => some .banBothL
  | .banBoth, .j => some .banBoth
  | .banBoth, .u => some .banBoth
  | .banBoth, .v => some .banBothV
  | .banBothV, .s => some .banBoth
  | .banBothV, .l => none
  | .banBothV, .S => some .banBoth
  | .banBothV, .L => some .banBothL
  | .banBothV, .j => some .banBoth
  | .banBothV, .u => some .banBoth
  | .banBothV, .v => some .banBothV
  | .banBothL, .s => some .banBoth
  | .banBothL, .l => some .banBoth
  | .banBothL, .S => some .banBoth
  | .banBothL, .L => none
  | .banBothL, .j => some .banBoth
  | .banBothL, .u => some .banBoth
  | .banBothL, .v => some .banBothV

def Accept (P : Mode → State → Prop) (m : Mode) (o : Tag) (x : State) : Prop :=
  match filter m o with
  | none => False
  | some r => P r x

def Walk : Nat → Mode → State → Prop
  | 0, _, x => Valid x
  | n+1, m, x => Valid x ∧ Next (Accept (Walk n) m) x
end Five.Cuts
