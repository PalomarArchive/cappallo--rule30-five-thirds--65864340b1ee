module

public import FiveThirds.Regroup

@[expose] public section

/-! ## Double -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

theorem longer (f : Layout x u) (q : Maximal x u a b n) (s : Common x u a b k)
    (p : 0<k) (l : k≤n) : Quiet x u b (a+k*b) := by
  obtain ⟨N,hN⟩ := late x (u.H+(a+k*b)+1)
  obtain ⟨i,hi,h,tr,y⟩ := s (N+u.first+a+1)
  obtain ⟨j,hj,g,ts,_⟩ := q.yes (N+u.first+a+1)
  obtain ⟨_,gi⟩ := f.visiblePrevious q.p (by omega) tr.1 h
  obtain ⟨_,gj⟩ := f.visiblePrevious q.p (by omega) ts.1 g
  have d := trainSplit f q.toOriented tr (ts.take (by omega)) y (ts.2 k (by omega))
  have di : Diverge x (u.H+(a+k*b)) (i-a) (j-a) := by
    rw [show u.H+(a+k*b)=a+(u.H+k*b) by omega]
    constructor
    · apply (Same.take ((Same.symm gi).trans gj) (m:=a) (by omega)).join
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)];exact d.1
    rw [← Nat.add_assoc (i-a),← Nat.add_assoc (j-a),Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact d.2
  apply twigOfSplit (hN _ (by omega)) (hN _ (by omega)) di _ _ (by have := f.positive q.p;omega)
  · rw [← Nat.add_assoc,Nat.sub_add_cancel (by omega)];exact tr.done f q.q
  · rw [← Nat.add_assoc,Nat.sub_add_cancel (by omega)]
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (f.before q.q tr.lastGap).symm

structure Double (x : Nat → α) (e : Nat) (u : Data) (a b n : Nat) : Prop extends
    Maximal x u a b n where
  w : Level x e u
  single : Common x u a b 1
  np : 0<n
  many : Quiet x u b (a+b)
  low : 3*u.W e+2*u.D<a+b
  smallW : u.W e<u.a
  lower : u.b<2*u.W e

theorem doubleOf (w : Level x e u) (q : Maximal x u a b n) (bad : ¬Regular x u a b n) :
    Double x e u a b n := by
  unfold Regular at bad
  simp only [not_forall,not_not] at bad
  obtain ⟨k,p,l,h⟩ := bad
  have t := longer w.toLayout q h p l
  have co := w.normal q.p q.q q.ne q.dir t
  obtain ⟨_,_,_,ps⟩ := w.firstPos
  have lo := ps.lower
  have o := w.ord
  have := w.rest
  have := w.init
  have := w.total
  have := q.sum
  have := q.q
  have := Nat.le_mul_of_pos_left b p
  unfold Data.ok at *
  have kk : k=1 := by
    by_contra hk
    have := Nat.mul_le_mul_right b (show 2≤k by omega)
    omega
  subst k
  rw [Nat.one_mul] at t co
  exact ⟨q,w,h,by omega,t,by omega,by omega,lo⟩

namespace Double
variable (d : Double x e u a b n)
include d

theorem test (hi : u.first≤i) (hk : k≤a+b) :
    Alive x (u.H+k+2) (block x (u.H+k+2) (i-1)) := by
  by_contra bad
  have he : u.S+u.g≤i := hi
  have fail : Failed x u (i-u.S) k := by
    refine ⟨by omega,?_⟩
    rwa [Nat.add_sub_cancel' (by omega)]
  have co := d.w.fail d.p d.q d.ne d.dir d.many fail hk
  obtain ⟨_,_,_,ps⟩ := d.w.firstPos
  have := ps.pay
  have := d.w.total
  have := d.sum
  omega

theorem noLong (h : a+b+u.a≤k) (extra : Quiet x u b k) : False := by
  have := d.w.normal d.p d.q d.ne d.dir extra
  have := d.lower
  have := d.w.total
  have := d.sum
  have := d.w.ord
  have := d.w.rest
  have := d.w.init
  unfold Data.ok at *
  omega
end Double
end Five
end
end

/-! ## Extend -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

namespace Double
variable (d : Double x e u a b n)
include d

theorem copy (hi : u.first≤i) (hr : u.ok r) (h : x (i-1)=u.last x r)
    (mark : u.Mark x i) (le : l≤a+b) :
    ∃ j, Alive x (u.H+(r+l)+1) (block x (u.H+(r+l)+1) j) ∧
      u.Gap x j r ∧ Same x i (j+r) (u.H+l+1) := by
  obtain ⟨N,w⟩ := late x (u.H+(r+l)+1)
  obtain ⟨z,hz,eq⟩ := d.test hi le (N+r+u.first)
  have e := block_eq.mp eq.symm
  have pre := (e 0 (by omega)).symm.trans h
  have m := e.skip 1 (m:=u.H+l+1) (by omega)
  have pos := d.w.rest
  have p : 0<i := by unfold Data.first at hi; omega
  rw [Nat.sub_add_cancel p] at m
  obtain ⟨_,g⟩ := d.w.visiblePrevious hr (by omega : u.first<z+1)
    (mark.trans (m.take (by omega))) (by simpa using pre)
  exact ⟨z+1-r,w _ (by omega),g,by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem split (hi : u.first≤i) (hj : u.first≤j) (hr : u.ok r)
    (pi : x (i-1)=u.last x r) (pj : x (j-1)=u.last x r)
    (mi : u.Mark x i) (le : l≤a+b) (dv : Diverge x (u.H+l) i j) :
    ∃ y z, Alive x (u.H+(r+l)+1) (block x (u.H+(r+l)+1) y) ∧
      Alive x (u.H+(r+l)+1) (block x (u.H+(r+l)+1) z) ∧
      u.Gap x y r ∧ Same x i (y+r) (u.H+l+1) ∧ Diverge x (u.H+(r+l)) y z := by
  obtain ⟨y,f,g,m⟩ := d.copy hi hr pi mi le
  obtain ⟨z,h,t,q⟩ := d.copy hj hr pj (mi.trans (dv.1.take (by omega))) le
  refine ⟨y,z,f,h,g,m,?_⟩
  rw [show u.H+(r+l)=r+(u.H+l) by omega]
  constructor
  · apply (Same.take ((Same.symm g).trans t) (m:=r) (by omega)).join
    exact ((m.take (by omega)).symm.trans dv.1).trans (q.take (by omega))
  rw [← Nat.add_assoc y,← Nat.add_assoc z]
  exact fun e => dv.2 ((m _ (by omega)).trans (e.trans (q _ (by omega)).symm))

theorem fixed (hi : u.first≤i) (hj : u.first≤j) (hr : u.ok r)
    (pi : x (i-1)=u.last x r) (pj : x (j-1)=u.last x r)
    (ai : u.Gap x i a) (aj : u.Gap x j a) (bi : u.Gap x (i+a) b) (bj : u.Gap x (j+a) b)
    (hs : u.ok s) (ht : u.ok t) (gi : u.Gap x (i+a+b) s) (gj : u.Gap x (j+a+b) t) :
    s=t := by
  by_contra bad
  have dv : Diverge x (u.H+(a+b)) i j := by
    rw [show u.H+(a+b)=a+(b+u.H) by omega]
    constructor
    · exact (Same.take ((Same.symm ai).trans aj) (m:=a) (by omega)).join ((Same.symm bi).trans bj)
    rw [← Nat.add_assoc i,← Nat.add_assoc j,← Nat.add_assoc (i+a),← Nat.add_assoc (j+a)]
    intro h
    exact bad (d.w.gapType hs ht ((d.w.read hs gi).trans (h.trans (d.w.read ht gj).symm)))
  obtain ⟨y,z,f,h,_,m,dd⟩ := d.split hi hj hr pi pj (d.w.mark d.p ai) (by omega) dv
  have bg : u.Gap x (y+r+a) b := Same.trans bi (m.skip a (by omega))
  have hp := d.w.positive d.p
  have ord := d.w.ord
  have low : u.a≤r := by rcases hr with z|z <;> omega
  apply d.noLong (k:=r+(a+b)) (by omega)
  apply twigOfSplit f h dd _ _ (by omega)
  · rw [← Nat.add_assoc,← Nat.add_assoc];exact d.w.finish d.q bg
  · rw [← Nat.add_assoc,← Nat.add_assoc];exact (d.w.before d.q bg).symm
end Double
end Five
end
end

/-! ## Extras -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

def Triple (x : Nat → α) (u : Data) (r s t : Nat) :=
  ∃ i, u.first≤i ∧ x (i-1)=u.last x r ∧ u.Gap x i s ∧ u.Gap x (i+s) t

def Branches (x : Nat → α) (u : Data) (r s a b : Nat) :=
  Triple x u r s a ∧ Triple x u r s b

def Twin (x : Nat → α) (u : Data) (r s k : Nat) :=
  ∃ w ∈ forks x u (u.H+k), (∀ e : k-1<u.H+k, w ⟨k-1,e⟩ = u.last x s) ∧
    (∀ e : k-s-1<u.H+k, w ⟨k-s-1,e⟩ = u.last x r)

namespace Double
variable (d : Double x e u a b n)
include d

theorem twin (hr : u.ok r) (hs : u.ok s) (br : Branches x u r s a b)
    (lo : s<k) (le : k≤s+u.a) : Twin x u r s k := by
  obtain ⟨⟨i,hi,p,g,a1⟩,j,hj,q,h,b1⟩ := br
  have dv : Diverge x (u.H+s) i j := by
    rw [Nat.add_comm]
    refine ⟨(Same.symm g).trans h,?_⟩
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact gapNe d.w.toLayout d.toOriented a1 b1
  have sum := d.sum
  have ord := d.w.ord
  have pos := d.w.positive hs
  have small : u.a ≤ r := by rcases hr with z|z <;> omega
  have ub : s≤a+b := by rcases hs with z|z <;> omega
  obtain ⟨y,z,f,t,pr,m,dd⟩ := d.split hi hj hr p q (d.w.mark hs g) ub dv
  have bg : u.Gap x (y+r) s := Same.trans g (m.take (by omega))
  let v := r+s-k
  have ev : v+k=r+s := by unfold v;omega
  have sp := rightSpecial (n:=u.H+k) (trim f v (by omega)) (trim t v (by omega))
      (dd.1.skip _ (by omega)) (by
        rw [show y+v+(u.H+k)=y+(u.H+(r+s)) by omega,show z+v+(u.H+k)=z+(u.H+(r+s)) by omega]
        exact dd.2)
  refine ⟨_,mem_filter.mpr ⟨sp,by omega,?_⟩,?_,?_⟩
  · intro l hl _
    unfold block;dsimp
    rw [show y+v+(u.H+k-u.H+l)=y+r+s+l by omega]
    exact (d.w.finish hs bg l hl).symm
  · intro l
    unfold block;dsimp
    rw [show y+v+(k-1)=y+r+s-1 by omega]
    exact (d.w.before hs bg).symm
  intro l
  unfold block;dsimp
  rw [show y+v+(k-s-1)=y+r-1 by omega]
  exact (d.w.before hr pr).symm

theorem plus (hs : u.ok s) (ar : Branches x u a s a b) (br : Branches x u b s a b)
    (lo : s<k) (le : k≤s+u.a) : 2≤fee x u (u.H+k) := by
  obtain ⟨y,hy,sy,py⟩ := d.twin d.p hs ar lo le
  obtain ⟨z,hz,sz,pz⟩ := d.twin d.q hs br lo le
  have ord := d.w.ord
  have eq := d.sum
  have ne : y≠z := by
    rintro rfl
    exact d.ne (d.w.prevType d.p d.q ((py (by omega)).symm.trans (pz (by omega))))
  obtain ⟨r,hr,rs,tr⟩ : ∃ r, u.ok r ∧ s≠r ∧ Twig x u r k := by
    rcases d.either hs with h|h
    · have := d.p
      unfold Data.ok at *
      exact ⟨b,d.q,by have := d.ne;omega,d.many _ (by omega) (by omega)⟩
    exact ⟨a,d.p,by have := d.ne;omega,d.dir _ (by omega)⟩
  obtain ⟨v,hv,pv⟩ := tr
  have ny : v≠y := by
    rintro rfl
    exact rs (d.w.prevType hs hr ((sy (by omega)).symm.trans (pv (by omega))))
  have nz : v≠z := by
    rintro rfl
    exact rs (d.w.prevType hs hr ((sz (by omega)).symm.trans (pv (by omega))))
  have h : ({v,y,z} : Finset _) ⊆ forks x u (u.H+k) := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have m := card_le_card h
  simp [ny,nz,ne] at m
  unfold fee;omega

theorem only (hs : u.ok s) (ar : Branches x u a s a b) (br : Branches x u b s a b) : False := by
  have sum := d.sum
  have ord := d.w.ord
  have bd : s+u.a≤a+b := by rcases hs with z|z <;> omega
  have count (m : Nat) : min (a+b) (m-(u.H+1))+min u.a (m-(u.H+s+1)) ≤ pile x u m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pile]
      by_cases r : u.H<m ∧ m≤u.H+(a+b)
      · have c := addTwo d.w.toLayout d.p d.q d.ne (d.dir (m-u.H) (by omega))
          (d.many _ (by omega) (by omega)) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at c
        by_cases q : u.H+s<m ∧ m≤u.H+s+u.a
        · have t := d.plus hs ar br (k:=m-u.H) (by omega) (by omega)
          rw [Nat.add_sub_cancel' (by omega)] at t
          omega
        omega
      omega
  have := d.w.rest
  have := d.w.init
  have := d.w.total
  have := d.lower
  unfold Data.ok at *
  have co := d.w.basic (m:=u.H+(a+b)) (by omega) (by omega) (count _)
  omega
end Double
end Five
end
end

/-! ## Grammar -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}


def Pick (x : Nat → α) (u : Data) (a b r t : Nat) :=
  ∃ i, u.first≤i ∧ x (i-1)=u.last x r ∧ u.Gap x i a ∧
    u.Gap x (i+a) b ∧ u.Gap x (i+a+b) t

theorem Pick.triple (h : Pick x u a b r t) : Triple x u r a b := by
  obtain ⟨i,l,p,g,q,_⟩ := h
  exact ⟨i,l,p,g,q⟩

namespace Double
variable (d : Double x e u a b n)
include d

theorem pairs : Branches x u a b a b ∧ Triple x u b b a := by
  obtain ⟨i,hi,p,h,z⟩ := d.single u.first
  obtain ⟨j,hj,q,t,y⟩ := d.yes u.first
  have := d.np
  have b1 := t.2 1 (by omega)
  rw [Nat.one_mul] at z b1
  refine ⟨⟨⟨i,hi,p,h.begin,z⟩,⟨j,hj,q,t.begin,b1⟩⟩,j+n*b,by omega,?_,t.lastGap,?_⟩
  · have e := d.w.before d.q (t.2 (n-1) (by omega))
    have eq : (n-1)*b+b=n*b := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
    rw [show j+(n-1)*b+b=j+n*b by omega] at e
    exact e.symm
  rwa [Nat.succ_mul,← Nat.add_assoc] at y

theorem noBBB (h : Triple x u b b b) : False := d.only d.q d.pairs.1 ⟨d.pairs.2,h⟩

theorem select (ht : u.ok t) : ∃ r, u.ok r ∧ Pick x u a b r t := by
  obtain ⟨i,hi,p,q,y⟩ : ∃ i, u.first+a+1≤i ∧ x (i-1)=u.last x a ∧ u.Gap x i b ∧ u.Gap x (i+b) t := by
    rcases d.either ht with he|he <;> subst t
    · obtain ⟨i,h,p,q,z⟩ := d.single (u.first+a+1)
      rw [Nat.one_mul] at z
      exact ⟨i,h,p,q.begin,z⟩
    obtain ⟨i,h,p,q,z⟩ := d.yes (u.first+a+1)
    have := d.np
    exact ⟨i,h,p,q.begin,by simpa using q.2 1 (by omega)⟩
  obtain ⟨l,g⟩ := d.w.visiblePrevious d.p (by omega) (d.w.mark d.q q) p
  obtain ⟨r,hr,le,e⟩ := d.w.prev (by omega) (d.w.mark d.p g)
  have w := d.w.before hr e
  rw [Nat.sub_add_cancel (by omega)] at w
  exact ⟨r,hr,i-a,by omega,w.symm,g,by rwa [Nat.sub_add_cancel (by omega)],by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem pairing : ∃ t s, u.ok t ∧ u.ok s ∧ t≠s ∧ Pick x u a b a t ∧ Pick x u a b b s := by
  obtain ⟨r,hr,p⟩ := d.select d.p
  obtain ⟨s,hs,q⟩ := d.select d.q
  have ne : r≠s := by
    rintro rfl
    obtain ⟨i,hi,pi,ai,bi,z⟩ := p
    obtain ⟨j,hj,pj,aj,bj,y⟩ := q
    exact d.ne (d.fixed hi hj hr pi pj ai aj bi bj d.p d.q z y)
  rcases d.either hr with rfl|rfl <;> rcases d.either hs with rfl|rfl
  · contradiction
  · exact ⟨_,_,d.p,d.q,d.ne,p,q⟩
  · exact ⟨_,_,d.q,d.p,d.ne.symm,q,p⟩
  contradiction

theorem bAA : Triple x u b a a := by
  obtain ⟨j,hj,g⟩ := d.w.seen d.q u.first
  have p := d.w.positive d.p
  have q := d.w.positive d.q
  have ex : ∃ i, j+b≤i ∧ u.Gap x i a ∧ u.Gap x (i+a) a := by
    obtain ⟨z,hz,prev,tr,y⟩ := d.pp d.w.toLayout (j+b+a+1)
    obtain ⟨_,w⟩ := d.w.visiblePrevious d.p (by omega) tr.1 prev
    rw [Nat.zero_mul,Nat.add_zero] at y
    exact ⟨z-a,by omega,w,by rwa [Nat.sub_add_cancel (by omega)]⟩
  let i := Nat.find ex
  obtain ⟨l,v,y⟩ := (Nat.find_spec ex : j+b≤i ∧ u.Gap x i a ∧ u.Gap x (i+a) a)
  obtain ⟨r,hr,hz,t⟩ := d.w.prev (by omega) (d.w.mark d.p v)
  have w := d.w.before hr t
  rw [Nat.sub_add_cancel (by omega)] at w
  rcases d.either hr with he|he <;> subst r
  · have lt : i-a<j+b := by
      by_contra bad
      exact Nat.find_min ex (show i-a<i by omega) ⟨by omega,t,by rwa [Nat.sub_add_cancel (by omega)]⟩
    have le : j<i-a := by
      by_contra bad
      by_cases e : i-a=j
      · rw [e] at t
        exact d.ne (d.w.gapUnique d.p d.q t g)
      have z := ((d.w.loop _ d.p).transfer t).gap (j-(i-a)) (by omega) (by omega)
      rw [show i-a+(j-(i-a))=j by omega] at z
      exact z ((Same.symm (d.w.mark d.p t)).trans (d.w.mark d.q g))
    have z := ((d.w.loop _ d.q).transfer g).gap (i-a-j) (by omega) (by omega)
    rw [show j+(i-a-j)=i-a by omega] at z
    exact (z ((Same.symm (d.w.mark d.q g)).trans (d.w.mark d.p t))).elim
  exact ⟨i,by omega,w.symm,v,y⟩

theorem noAAA (h : Triple x u a a a) : False := by
  obtain ⟨_,_,_,_,_,p,q⟩ := d.pairing
  exact d.only d.p ⟨h,p.triple⟩ ⟨d.bAA,q.triple⟩
end Double
end Five
end
end
