module

public import FiveThirds.Infinite

@[expose] public section

/-! ## Code -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

def Apart (x : Nat → α) := ∀ i j, i<j → ∃ m, ¬ Same x i j m

/-- F counts the output before a letter. Letters that give the empty
string have already been identified. -/
structure Code (x : Nat → α) (y : Nat → β) (F : Nat → Nat) : Prop where
  mono : Monotone F
  unbounded : ∀ n, ∃ i, n < F i
  equal : ∀ i j, x i=x j → F (i+1)+F j=F (j+1)+F i ∧
    Same y (F i) (F j) (F (i+1)-F i)
  erased : ∀ i j, F i=F (i+1) → F j=F (j+1) → x i=x j

namespace Code
variable (c : Code x y F)
include c

theorem monot (h : i≤j) : F i≤F j := c.mono h

theorem carry (h : Same x i j n) :
    F (i+n)+F j=F (j+n)+F i ∧ Same y (F i) (F j) (F (i+n)-F i) := by
  induction n with
  | zero => simp [Same,Nat.add_comm]
  | succ n ih =>
    obtain ⟨eq,g⟩ := ih (h.take (by omega))
    obtain ⟨step,add⟩ := c.equal _ _ (h n (by omega))
    have := c.monot (show i≤i+n by omega)
    have := c.monot (show j≤j+n by omega)
    have := c.monot (show i+n≤i+n+1 by omega)
    refine ⟨by rw [← Nat.add_assoc,← Nat.add_assoc j n]; omega,?_⟩
    rw [show F (i+(n+1))-F i=(F (i+n)-F i)+(F (i+n+1)-F (i+n)) by rw [← Nat.add_assoc];omega]
    apply g.join
    rw [show F i+(F (i+n)-F i)=F (i+n) by omega,show F j+(F (i+n)-F i)=F (j+n) by omega]
    exact add

theorem apart (del : Delayed y) : Apart x := by
  intro i j h
  by_contra bad
  simp only [not_exists,not_not] at bad
  have lt : F i<F j := by
    have := c.monot (show i≤j by omega)
    by_contra nh
    obtain ⟨k,hk⟩ := c.unbounded (F i)
    have flat (t : Nat) : F (i+t)≤F i := by
      induction t with
      | zero => simp
      | succ t ih =>
        have q := (c.carry (bad t)).1
        have := c.monot (show i+(t+1)≤j+t by omega)
        omega
    have := flat k
    have := c.monot (show k≤i+k by omega)
    omega
  obtain ⟨m,ne⟩ := delayedApart del lt
  obtain ⟨k,hk⟩ := c.unbounded (F i+m)
  have := c.monot (show k≤i+k by omega)
  exact ne ((c.carry (bad k)).2.take (by omega))
end Code

theorem Apart.split (h : Apart x) (lt : i<j) (same : Same x i j n) :
    ∃ k, Diverge x n (i+k) (j+k) := by
  obtain ⟨m,t⟩ := h i j lt
  by_contra bad
  have aux (k : Nat) : Same x i j (n+k) := by
    induction k with
    | zero => exact same
    | succ k ih =>
      apply addSame ih
      rw [Nat.add_comm n k,← Nat.add_assoc,← Nat.add_assoc j]
      exact Classical.byContradiction fun h => bad ⟨k,ih.skip _ (by omega),h⟩
  exact t ((aux m).take (by omega))

theorem Apart.fork (h : Apart x) (n : Nat) : ∃ i j, Diverge x n i j := by
  obtain ⟨i,j,_,lt,s⟩ := collision x n 0
  obtain ⟨k,w⟩ := h.split lt s
  exact ⟨_,_,w⟩

theorem Apart.inc (h : Apart x) (low : Costs x) (K : Nat) :
    ∃ n, K≤n ∧ Inc x n ∧ p x n < 2*n := by
  obtain ⟨N,r⟩ := low 0
  let M := K+N
  by_contra bad
  have bound (k : Nat) : 2*k≤p x (M+k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain ⟨i,j,d⟩ := h.fork (M+k)
      have z : block x (M+k) i ∈ A x (M+k) :=
        mem_filter.mpr ⟨mem_univ _,_,found x _ i,_,found x _ j,rfl,
          (block_eq.mpr d.1).symm,d.ne⟩
      have := card_pos.mpr ⟨_,z⟩
      have := allCost x (M+k)
      have y := r (M+k) (by unfold M;omega)
      have t : ¬Inc x (M+k) := fun v => bad ⟨_,by unfold M;omega,v,by omega⟩
      unfold Inc at t
      rw [← Nat.add_assoc];omega
  have := bound (6*M+1)
  have := r (M+(6*M+1)) (by unfold M;omega)
  omega
end Five
end
end

/-! ## Marker -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

theorem nearMarker (h : Apart x) (inc : Inc x n) (d : Diverge x n r s)
    (p0 : p x n < 2*n) (z : Nat) : ∃ i, z≤i ∧ i<z+2*n ∧ Same x r i n := by
  have dup : ∃ i j, z≤i ∧ i<j ∧ j<z+2*n ∧ Same x i j n := by
    by_contra bad
    let f := fun i => block x n (z+i)
    have inj : Set.InjOn f (↑(range (2*n)) : Set Nat) := by
      intro i hi j hj eq
      simp only [mem_coe,mem_range] at hi hj
      rcases Nat.lt_trichotomy i j with t|t|t
      · exact (bad ⟨z+i,z+j,by omega,by omega,by omega,block_eq.mp eq⟩).elim
      · exact t
      exact (bad ⟨z+j,z+i,by omega,by omega,by omega,block_eq.mp eq.symm⟩).elim
    have sub : (range (2*n)).image f ⊆ factors x n := by
      intro b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact found _ _ _
    have t := card_le_card sub
    rw [card_image_of_injOn inj,card_range] at t
    unfold p at p0;omega
  obtain ⟨i,j,hi,ij,hj,e⟩ := dup
  obtain ⟨t,w⟩ := h.split ij e
  have ex : ∃ k, Same x r (i+k) n := ⟨t,block_eq.mp (inc.common w d)⟩
  let k := Nat.find ex
  have mk : Same x r (i+k) n := Nat.find_spec ex
  refine ⟨i+k,by omega,?_,mk⟩
  by_contra bad
  have walk (a : Nat) (ha : a≤k) : Same x (i+a) (j+a) n := by
    induction a with
    | zero => exact e
    | succ a ih =>
      exact inc.nextEq d (Nat.find_min ex (m:=a) (by change a<k;omega)) (ih (by omega))
  have back := walk (i+k-j) (by omega)
  rw [show j+(i+k-j)=i+k by omega] at back
  exact Nat.find_min ex (m:=i+k-j) (by change i+k-j<k;omega) (mk.trans back.symm)

namespace Code
variable (c : Code x y F)
include c

theorem flatEq (w : F i=F (i+n)) (q : F j=F (j+n)) : Same x i j n := by
  intro t ht
  have := c.monot (show i≤i+t by omega)
  have := c.monot (show i+t+1≤i+n by omega)
  have := c.monot (show i+t≤i+t+1 by omega)
  have := c.monot (show j≤j+t by omega)
  have := c.monot (show j+t+1≤j+n by omega)
  have := c.monot (show j+t≤j+t+1 by omega)
  exact c.erased _ _ (by omega) (by omega)

theorem exit (i : Nat) : ∃ j, i≤j ∧ F i=F j ∧ F j<F (j+1) := by
  have ex : ∃ m, F i < F (i+m+1) := by
    obtain ⟨m,h⟩ := c.unbounded (F i)
    exact ⟨m,lt_of_lt_of_le h (c.monot (by omega))⟩
  let m := Nat.find ex
  have h : F i < F (i+m+1) := Nat.find_spec ex
  have v : F i=F (i+m) := by
    have := c.monot (show i≤i+m by omega)
    by_contra bad
    have z : 0<m := by by_contra e;rw [show m=0 by omega,Nat.add_zero] at bad;omega
    have a := Nat.find_min ex (m:=m-1) (show m-1<m by omega)
    rw [show i+(m-1)+1=i+m by omega] at a
    omega
  exact ⟨i+m,by omega,v,by omega⟩

theorem sameExit (inc : Inc x n) (base : F r=F (r+n+1))
    (u : F i=F (i+n)) (v : F j=F (j+n))
    (p : F (i+n)<F (i+n+1)) (q : F (j+n)<F (j+n+1)) : x (i+n)=x (j+n) := by
  have := c.monot (show r≤r+n by omega)
  have := c.monot (show r+n≤r+n+1 by omega)
  have hr : F r=F (r+n) := by omega
  have d : Diverge x n r i := ⟨c.flatEq hr u,fun he => by have := (c.equal _ _ he).1;omega⟩
  have d' : Diverge x n r j := ⟨c.flatEq hr v,fun he => by have := (c.equal _ _ he).1;omega⟩
  rcases inc.single d.symm d' with e|e
  · exact (d.symm.ne e.symm).elim
  exact (block_eq.mp e n (by omega)).symm
end Code
end Five
end
end

/-! ## Bounded -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

namespace Code
variable (c : Code x y F)
include c

theorem zeroSplit (inc : Inc x n) (base : F r=F (r+n+1)) (d : Diverge x n i j) :
    F i=F (i+n) := by
  obtain ⟨t,ht,eq,p⟩ := c.exit (r+n)
  have := c.monot (show r≤r+n by omega)
  have := c.monot (show r+n≤r+n+1 by omega)
  have := c.monot (show r≤t-n by omega)
  have := c.monot (show t-n≤t by omega)
  have hr : F r=F (r+n) := by omega
  have he : F (t-n)=F (t-n+n) := by rw [Nat.sub_add_cancel (by omega)];omega
  have dv : Diverge x n r (t-n) := by
    refine ⟨c.flatEq hr he,?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    intro h
    have := (c.equal _ _ h).1
    omega
  have := (c.carry (block_eq.mp (inc.common dv d))).1
  omega

theorem simulate (inc : Inc x n) (base : F r=F (r+n+1))
    (h : Same x i j n) :
    ∃ k, Same x (i+1) k n ∧ F (i+n+1)+F (j+n)=F (k+n)+F (i+n) ∧
      Same y (F (i+n)) (F (j+n)) (F (i+n+1)-F (i+n)) := by
  by_cases eq : x (i+n)=x (j+n)
  · obtain ⟨l,m⟩ := c.equal _ _ eq
    exact ⟨j+1,(addSame h eq).skip 1 (by omega),by rw [show j+1+n=j+n+1 by omega];omega,m⟩
  have dv : Diverge x n i j := ⟨h,eq⟩
  have fi := c.zeroSplit inc base dv
  have fj := c.zeroSplit inc base dv.symm
  have := c.monot (show i+n≤i+n+1 by omega)
  by_cases z : F (i+n)=F (i+n+1)
  · have := c.monot (show i≤i+1 by omega)
    have := c.monot (show i+1≤i+n+1 by omega)
    refine ⟨j,c.flatEq ?_ fj,by omega,?_⟩
    · rw [show i+1+n=i+n+1 by omega];omega
    simp [z,Same]
  obtain ⟨t,l,p,pp⟩ := c.exit (j+n)
  have := c.monot (show j≤t-n by omega)
  have := c.monot (show t-n≤t by omega)
  have ff : F (t-n)=F (t-n+n) := by rw [Nat.sub_add_cancel (by omega)];omega
  have ov := c.sameExit inc base fi ff (by omega) (by rw [Nat.sub_add_cancel (by omega)];exact pp)
  have u := (addSame (c.flatEq fi ff) ov).skip 1 (m:=n) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at ov
  obtain ⟨e,m⟩ := c.equal _ _ ov
  exact ⟨t-n+1,u,by rw [show t-n+1+n=t+1 by omega];omega,by rwa [p]⟩

theorem noFlat (del : Delayed y) (inc : Inc x n) (base : F r=F (r+n+1))
    (h : Same x i j n) (lt : F (i+n)<F (j+n)) : False := by
  have aux (m i j : Nat) (h : Same x i j n) :
      Same y (F (i+n)) (F (j+n)) (F (i+m+n)-F (i+n)) := by
    induction m generalizing i j with
    | zero => simp [Same]
    | succ m ih =>
      obtain ⟨k,g,l,s⟩ := c.simulate inc base h
      have := c.monot (show i+n≤i+n+1 by omega)
      have := c.monot (show i+n+1≤i+(m+1)+n by omega)
      rw [show F (i+(m+1)+n)-F (i+n)=(F (i+n+1)-F (i+n))+(F (i+(m+1)+n)-F (i+n+1)) by omega]
      apply s.join
      rw [show F (i+n)+(F (i+n+1)-F (i+n))=F (i+n+1) by omega,
          show F (j+n)+(F (i+n+1)-F (i+n))=F (k+n) by omega,
          show i+n+1=i+1+n by omega,show i+(m+1)=i+1+m by omega]
      exact ih _ _ g
  obtain ⟨N,ne⟩ := delayedApart del lt
  obtain ⟨m,hm⟩ := c.unbounded (N+F (i+n))
  have := c.monot (show m≤i+m+n by omega)
  exact ne ((aux m i j h).take (by omega))

theorem bounded (del : Delayed y) (low : Costs x) : ∃ k, 0<k ∧ ∀ i, F i<F (i+k) := by
  obtain ⟨n,_,inc,_⟩ := (c.apart del).inc low 1
  by_contra bad
  have ex (k : Nat) (hk : 0<k) : ∃ i, F i=F (i+k) := by
    by_contra no
    exact bad ⟨k,hk,fun i => lt_of_le_of_ne (c.monot (by omega)) (fun h => no ⟨i,h⟩)⟩
  obtain ⟨r,base⟩ := ex (n+1) (by omega)
  rw [← Nat.add_assoc] at base
  obtain ⟨m,hm⟩ := c.unbounded (F (r+n))
  obtain ⟨i,h⟩ := ex (m+n+1) (by omega)
  have := c.monot (show m≤i+(m+n+1) by omega)
  have := c.monot (show i≤i+n by omega)
  have := c.monot (show i+n≤i+(m+n+1) by omega)
  have := c.monot (show r≤r+n by omega)
  have := c.monot (show r+n≤r+n+1 by omega)
  exact c.noFlat del inc base (i:=r) (j:=i) (c.flatEq (by omega) (by omega)) (by omega)
end Code
end Five
end
end
