module

public import Std
public import FiveThirds.Observation
public import FiveThirds.Cuts

@[expose] public section

/-! ## Sharp -/

section
/-!
A sharp complexity threshold for infinite words without early repetitions.
Local comparisons for Lemma 4.1 and the four-gap condition in Section 6.
All errors in this file are additive. The rest of the formalization constructs the decompositions and uses strict integer bounds.
-/

namespace Sharp
set_option maxHeartbeats 1500000

variable {α : Type} {x y : Nat → α}

def Match (x : Nat → α) (i j n : Nat) : Prop :=
  ∀ t, t < n → x (i+t) = x (j+t)

def Safe (x : Nat → α) (bound error : Nat) : Prop :=
  ∀ i j n, i < j → n ≤ bound → Match x i j n → n ≤ j + error

/-- y starts at the left endpoint of the gap containing S.
The portion of y from f onwards is the actual tail of x. -/
structure Marks (x y : Nat → α) (S f l k a b H : Nat) : Prop where
  small : 0 < a
  order : a < b
  first : l = a ∨ l = b
  next : k = a ∨ k = b
  inside : f < l
  tail : ∀ t, x (S+t) = y (f+t)
  left : Match y 0 l H
  right : Match y l (l+k) H
  extend : l = k → Match y 0 l (H+l)
  perLeft : Match y 0 a (H-a)
  perRight : Match y l (l+a) (H-a)

variable {S f l k a b H D e : Nat}

private theorem transfer {i j n bound : Nat}
    (tail : ∀ t, x (S+t) = y (f+t)) (safe : Safe x bound e)
    (lt : i < j) (cap : n ≤ bound) (m : Match y i j n) :
    n + f ≤ S+j+e+2*(f-i) := by
  let d := f-i
  have l1 : f ≤ i+d := by omega
  have l2 : f ≤ j+d := by omega
  have cmp : Match x (S+(i+d-f)) (S+(j+d-f)) (n-d) := by
    intro t ht
    rw [Nat.add_assoc, Nat.add_assoc, tail, tail]
    rw [show f+(i+d-f+t) = i+(d+t) by omega,
        show f+(j+d-f+t) = j+(d+t) by omega]
    exact m _ (by omega)
  have h := safe _ _ _ (by omega) (by omega) cmp
  omega

/-- Local comparisons at the third gap. For distinct first and second
types either the third equals the first or it equals the second. -/
def Third (y : Nat → α) (l k H : Nat) : Prop :=
  Match y 0 (l+k) (l+H) ∨ Match y l (l+k) (k+H)

/-- The strengthened positional estimate of Lemma 4.1. The mixed-pair
lower bound on S+D+g+e is l, the actual first length, which may be a. -/
theorem position (w : Marks x y S f l k a b H)
    (third : l ≠ k → Third y l k H)
    (id : H+D = a+b) (safe : Safe x (H+2*b) e)
    (g : Nat) (rem : g+f=l) :
    b ≤ 2*(S+D+e) ∧ g ≤ S+D+e+a ∧
    a+b+g ≤ S+D+e+2*l ∧
    (l = k → a+b+g ≤ S+D+e+l) ∧
    (l ≠ k → l ≤ S+D+e+g ∧ (g ≤ S+D+e ∨ a+b ≤ S+D+e+g)) := by
  obtain ⟨ha,hb,hl,hk,hf,tail,left,right,ext,pl,pr⟩ := w
  have h1 := transfer tail safe (by omega) (by omega) left
  have h2 := transfer tail safe (by omega) (by omega) right
  have h3 := transfer tail safe (by omega) (by omega) pl
  have h4 := transfer tail safe (by omega) (by omega) pr
  by_cases eq : l = k
  · have h5 := transfer tail safe (by omega) (by omega) (ext eq)
    omega
  · rcases third eq with pq | qq
    · have h5 := transfer tail safe (by omega) (by omega) pq
      omega
    · have h5 := transfer tail safe (by omega) (by omega) qq
      omega

/-- When P Q P Q is present, the match at distance l+k extends across Q too.
This is the extra condition for the second output type in the moved case. -/
theorem four (w : Marks x y S f l k a b H)
    (order : l ≠ k) (id : H+D = a+b) (safe : Safe x (H+2*b) e)
    (g : Nat) (rem : g+f=l)
    (list : Match y 0 (l+k) (l+k+H)) : g+k ≤ S+D+e := by
  have ha := w.small
  have hb := w.order
  have hl := w.first
  have hk := w.next
  have h5 := transfer w.tail safe (by omega) (by omega) list
  omega

/-- The estimate needed for a full preceding P and the multiple-run case. -/
theorem fullPreceding (w : Marks x y S f l k a b H)
    (third : l ≠ k → Third y l k H)
    (id : H+D = a+b) (safe : Safe x (H+2*b) e)
    (g : Nat) (rem : g+f=l) :
    a+b ≤ 3*(S+D+e)+g := by
  obtain ⟨h,_,_,eq,mix⟩ := position w third id safe g rem
  have hl := w.first
  have hb := w.order
  omega

/-- Arithmetic for the six pairs in the construction. The lengths are
a, b=2g, the prefix length is s=a-1 and the common length is H=2s. -/
theorem sixPairs {s g : Nat} (ab : a < b)
    (ls : a=s+1) (bg : b=2*g) (hs : H=2*s) :
    s+a+g=H+g+1 ∧ H+g+a<s+a+b+g ∧ H+b<s+a+b ∧
    H+a<s+a+2*b ∧ H+a+b<s+2*a+2*b ∧ H+a<s+2*a+2*b := by omega

/-- An L step in the limit of a stationary cutoff. Its output ratio is
either above 3/4 or in [1/3,1/2). The latter interval cannot be an input. -/
def Long (a b D A B F : Nat) : Prop :=
    0 < a ∧ a ≤ b ∧ b ≤ 2*D ∧
    ∃ L : Nat, (L=a ∨ 2*a ≤ L) ∧ A=b ∧ B=a+b+L ∧ F=D+L ∧
    (3*(D+L)<2*b ∨ 5*D+L<2*(a+b))

theorem longCases {A B F : Nat} (w : Long a b D A B F) :
    (6*a < b ∧ 3*B < 4*A) ∨ (b < 2*a ∧ B ≤ 3*A ∧ 2*A < B) := by
  obtain ⟨ha,hb,hd,t,disc,id1,id2,id3,cost⟩ := w
  omega

theorem noThree {A B F u v w i j m : Nat}
    (p : Long a b D A B F) (q : Long A B F u v w)
    (r : Long u v w i j m) : False := by
  have := longCases p
  have h := longCases q
  have k := longCases r
  omega


end Sharp
end

/-! ## Position -/

section
namespace Five
set_option maxHeartbeats 2000000
variable {α : Type} {x y : Nat → α} {S f l k a b H D e g : Nat}

/-- A constant shift absorbs the finitely many early repetitions. -/
def Shifted (x : Nat → α) (e : Nat) :=
  ∀ i j n, i < j → Same x i j n → n < j+e

theorem shifted (del : Delayed x) : ∃ e, Shifted x e := by
  obtain ⟨N,h⟩ := del 1
  refine ⟨N+1,?_⟩
  intro i j n hi m
  by_cases l : N ≤ n
  · have := h _ _ _ l hi m
    omega
  omega

theorem sharper {i j n : Nat}
    (tail : ∀ t, x (S+t) = y (f+t)) (safe : Shifted x e)
    (lt : i < j) (m : Sharp.Match y i j n) :
    n + f < S+j+e+2*(f-i) := by
  let d := f-i
  have l1 : f ≤ i+d := by omega
  have l2 : f ≤ j+d := by omega
  have cmp : Same x (S+(i+d-f)) (S+(j+d-f)) (n-d) := by
    intro t ht
    rw [Nat.add_assoc, Nat.add_assoc, tail, tail]
    rw [show f+(i+d-f+t) = i+(d+t) by omega,
        show f+(j+d-f+t) = j+(d+t) by omega]
    exact m _ (by omega)
  have := safe _ _ _ (by omega) cmp
  omega

theorem lateMatch (del : Delayed x) (K : Nat) :
    ∃ N, ∀ i j n, N ≤ j → i < j → Same x i j n → n+K ≤ j := by
  obtain ⟨N,h⟩ := del K
  refine ⟨N+K,fun i j n l ij u => ?_⟩
  by_cases m : N ≤ n
  · exact h n i j m ij u
  omega

theorem future {i j n N K : Nat} (tail : ∀ t, x (S+t) = y (f+t))
    (h : ∀ i j n, N ≤ j → i < j → Same x i j n → n+K ≤ j)
    (lt : i < j) (m : Sharp.Match y i j n) (late : N+i ≤ j) :
    n + f + K ≤ S+j+2*(f-i) := by
  let d := f-i
  have l1 : f ≤ i+d := by omega
  have l2 : f ≤ j+d := by omega
  have cmp : Same x (S+(i+d-f)) (S+(j+d-f)) (n-d) := by
    intro t ht
    rw [Nat.add_assoc, Nat.add_assoc, tail, tail]
    rw [show f+(i+d-f+t) = i+(d+t) by omega,
        show f+(j+d-f+t) = j+(d+t) by omega]
    exact m _ (by omega)
  have := h _ _ _ (by omega) (by omega) cmp
  omega

theorem largeExcess (del : Delayed x) (K : Nat) :
    ∃ N, ∀ {y : Nat → α} {S f l k a b H D e g : Nat},
      Sharp.Marks x y S f l k a b H → (l ≠ k → Sharp.Third y l k H) →
      H+D=a+b → Shifted x e → g+f=l → N ≤ b → b+K ≤ 2*(S+D+e) := by
  obtain ⟨N,h⟩ := lateMatch del K
  refine ⟨2*(N+K)+2,?_⟩
  intro y S f l k a b H D e g w third id safe rem hb
  obtain ⟨ha,ab,hl,hk,hf,tail,left,right,ext,pl,pr⟩ := w
  have m1 := sharper tail safe (by omega) left
  have m2 := sharper tail safe (by omega) right
  have m3 := sharper tail safe (by omega) pl
  have m4 := sharper tail safe (by omega) pr
  have more (m : Nat) (eq : Sharp.Match y l (l+k) m) (h' : N ≤ S+g+k) : m+K ≤ S+g+k := by
    have cmp : Same x (S+g) (S+g+k) m := by
      intro t ht
      rw [Nat.add_assoc, Nat.add_assoc S g k,Nat.add_assoc,tail,tail,
        show f+(g+t)=l+t by omega,show f+(g+k+t)=l+k+t by omega]
      exact eq t ht
    exact h _ _ _ h' (by omega) cmp
  by_cases t : l = k
  · have m5 := sharper tail safe (by omega) (ext t)
    by_cases u : l=b
    · have := future tail h (by omega) (ext t) (by omega)
      omega
    omega
  · rcases third t with pq | qq
    · have m5 := future tail h (by omega) pq (by omega)
      by_cases u : l=b
      · omega
      have := more H right (by omega)
      omega
    · by_cases u : N ≤ S+g+k
      · have := more (k+H) qq u
        omega
      omega
end Five
end
