module

public import FiveThirds.Weights
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! ## Average -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

/-- Uniform lower and upper output counts in length-k windows. -/
def Box (F : Nat → Nat) (k A B : Nat) :=
  ∀ i, F i+A≤F (i+k) ∧ F (i+k)≤F i+B

theorem Box.scale (w : Box F k A B) (t : Nat) : Box F (t*k) (t*A) (t*B) := by
  intro i
  induction t with
  | zero => simp
  | succ t ih =>
    have := w (i+t*k)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc i]
    omega

theorem Box.parts (w : Box F k A B) (mo : Monotone F) (hk : 0<k) (i j : Nat)
    (eq : r+s=(t+1)*k) :
    F i+F j+t*A≤F (i+r)+F (j+s) ∧ F (i+r)+F (j+s)≤F i+F j+(t+2)*B := by
  have bd (n : Nat) : n/k*k≤n ∧ n<n/k*k+k := by
    have h := Nat.mod_add_div n k
    rw [Nat.mul_comm] at h
    have := Nat.mod_lt n hk
    omega
  obtain ⟨r1,r2⟩ := bd r
  obtain ⟨s1,s2⟩ := bd s
  have lo : t≤r/k+s/k := by
    by_contra bad
    have := Nat.mul_le_mul_right k (show r/k+s/k+1≤t by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at this
    rw [Nat.succ_mul] at eq;omega
  have hi : r/k+s/k≤t+1 := by
    by_contra bad
    have := Nat.mul_le_mul_right k (show t+1+1≤r/k+s/k by omega)
    rw [Nat.add_mul (r/k),Nat.succ_mul] at this;omega
  have lr := (w.scale (r/k) i).1
  have ls := (w.scale (s/k) j).1
  have := mo (show i+r/k*k≤i+r by omega)
  have := mo (show j+s/k*k≤j+s by omega)
  have yl := Nat.mul_le_mul_right A lo
  rw [Nat.add_mul] at yl
  constructor
  · omega
  by_cases q : r/k+s/k=t+1
  · have e : r/k*k+s/k*k=r+s := by rw [← Nat.add_mul,q,eq]
    have d := Nat.mul_le_mul_right B hi
    rw [Nat.add_mul,Nat.succ_mul] at d
    have ea := (w.scale (r/k) i).2
    have eb := (w.scale (s/k) j).2
    rw [show r/k*k=r by omega] at ea
    rw [show s/k*k=s by omega] at eb
    rw [Nat.succ_mul,Nat.succ_mul];omega
  have d := Nat.mul_le_mul_right B (show r/k+s/k≤t by omega)
  rw [Nat.add_mul] at d
  have ea := (w.scale (r/k+1) i).2
  have eb := (w.scale (s/k+1) j).2
  rw [Nat.succ_mul,Nat.succ_mul] at ea eb
  have := mo (show i+r≤i+(r/k*k+k) by omega)
  have := mo (show j+s≤j+(s/k*k+k) by omega)
  rw [Nat.succ_mul,Nat.succ_mul];omega

theorem refineBox (c : Code x y F) (del : Delayed y) (low : Costs x)
    (w : Box F k A B) (hk : 0<k) (M : Nat) :
    ∃ t D, M≤t ∧ (t+1)*A≤D ∧
      Box F ((4*t+4)*k) (D+(3*t+2)*A) (D+(3*t+4)*B) := by
  have ap := c.apart del
  obtain ⟨n,hn,inc,small⟩ := ap.inc low ((M+4)*k)
  have cmp : M+4≤n/k := (Nat.le_div_iff_mul_le hk).mpr hn
  let t := n/k-1
  have id : n/k=t+1 := by unfold t;omega
  have l := Nat.div_mul_le_self n k
  have ub := Nat.mod_add_div n k
  rw [Nat.mul_comm] at ub
  have := Nat.mod_lt n hk
  rw [id] at l ub
  obtain ⟨r,s,d⟩ := ap.fork n
  let D := F (r+(t+1)*k)-F r
  have g := w.scale (t+1) r
  refine ⟨t,D,by omega,by unfold D;omega,?_⟩
  intro i
  obtain ⟨z,hz,lz,eq⟩ := nearMarker ap inc d small i
  have cover : z+(t+1)*k≤i+(4*t+4)*k := by
    have := Nat.mul_le_mul_right k (show 2≤t+1 by omega)
    have hm := Nat.mod_lt n hk
    linarith
  have e := (c.carry (eq.take (m:=(t+1)*k) l)).1
  let j := z+(t+1)*k
  let L := i+(4*t+4)*k
  have size : z-i+(L-j)=(3*t+2+1)*k := by
    have en : (4*t+4)*k=(t+1)*k+(3*t+2+1)*k := by ring
    unfold L j;omega
  have both := w.parts c.mono hk i j size
  rw [show i+(z-i)=z by omega,show j+(L-j)=L by unfold j L; omega,
    show 3*t+2+2=3*t+4 by omega] at both
  unfold j L at both
  unfold D
  omega
end Five
end
end

/-! ## Uniform -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

theorem contract {D M : Nat} (h : 8*C*B < (8*C+(M+1)+8)*A)
    (l : 16*C+20≤t) (d : (t+1)*A≤D) :
    8*C*(D+(3*t+4)*B)<(8*C+M+8)*(D+(3*t+2)*A) := by
  have h1 := Nat.mul_lt_mul_of_pos_left h (show 0<3*t+4 by omega)
  have h2 := Nat.mul_le_mul_left (M+8) d
  have h3 := Nat.mul_le_mul_right A (show M+12+16*C≤M*t+5*t by
    have := Nat.le_mul_of_pos_right M (show 0<t by omega)
    omega)
  linarith

theorem uniform (c : Code x y F) (del : Delayed y) (low : Costs x) (C : Nat) :
    ∃ k A B, 0<k ∧ 0<A ∧ Box F k A B ∧ C*B < (C+1)*A := by
  have improve (M k A B : Nat) (hk : 0<k) (ha : 0<A) (w : Box F k A B)
      (h : 8*C*B < (8*C+M+8)*A) :
      ∃ k A B, 0<k ∧ 0<A ∧ Box F k A B ∧ C*B < (C+1)*A := by
    induction M generalizing k A B with
    | zero => exact ⟨k,A,B,hk,ha,w,by linarith⟩
    | succ M ih =>
      obtain ⟨t,D,l,d,v⟩ := refineBox c del low w hk (16*C+20)
      exact ih _ _ _ (Nat.mul_pos (by omega) hk)
        (by have := Nat.mul_pos (show 0<t+1 by omega) ha;omega) v (contract h l d)
  obtain ⟨k,hk,w⟩ := c.bounded del low
  have upper (s : Finset (Block α k)) :
      ∃ B, ∀ i, block x k i ∈ s → F (i+k)≤F i+B := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert b s _ ih =>
      obtain ⟨B,q⟩ := ih
      by_cases g : ∃ j, block x k j=b
      · obtain ⟨j,rfl⟩ := g
        refine ⟨B+F (j+k),?_⟩
        intro i hi
        rcases mem_insert.mp hi with e|e
        · have := (c.carry (block_eq.mp e)).1;omega
        have := q i e;omega
      exact ⟨B,fun i hi => q i ((mem_insert.mp hi).resolve_left (fun h => g ⟨i,h⟩))⟩
  obtain ⟨B,hB⟩ := upper (factors x k)
  exact improve (8*C*B) k 1 B hk (by omega)
    (fun i => ⟨w i,hB i (found _ _ _)⟩) (by rw [Nat.mul_one];omega)
end Five
end
end

/-! ## Offset -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

def shiftWord (y : Nat → β) (v : Nat) := fun i => y (v+i)

theorem Delayed.shift (h : Delayed y) (v : Nat) : Delayed (shiftWord y v) := by
  intro K
  obtain ⟨N,w⟩ := h (K+v)
  refine ⟨N,?_⟩
  intro n i j hn l s
  have m : Same y (v+i) (v+j) n := by
    intro t ht; rw [Nat.add_assoc,Nat.add_assoc v j]; exact s t ht
  have := w n _ _ hn (by omega) m
  omega

/-- An occurrence is specified by a long source block and an offset.
Its starting output symbol was emitted by the j-th source letter. -/
structure Record (x : Nat → α) (y : Nat → β) (F : Nat → Nat)
    (k n m B j : Nat) (v : Block β n) (u : Block α m) (r : Nat) : Prop where
  witness : ∃ i, block x m i=u ∧ block y n (F i+r)=v ∧
    F (i+j)≤F i+r ∧ F i+r<F (i+j+1) ∧ r<B ∧ F i+r+n≤F (i+m)

namespace Code
variable (c : Code x y F)
include c

theorem coverOutput (k : Nat) (p : F k≤r) :
    ∃ i, k≤i ∧ F i≤r ∧ r<F (i+1) := by
  obtain ⟨m,hm⟩ := c.unbounded r
  have ex : ∃ t, r<F (k+t+1) := ⟨m,lt_of_lt_of_le hm (c.monot (by omega))⟩
  let t := Nat.find ex
  refine ⟨k+t,by omega,?_,Nat.find_spec ex⟩
  by_contra bad
  have l : 0<t := by by_contra no; rw [show t=0 by omega,Nat.add_zero] at bad;omega
  have h := Nat.find_min ex (show t-1<t by omega)
  rw [show k+(t-1)+1=k+t by omega] at h
  omega

theorem record (w : Box F k A B) (len : B+n≤t*A)
    {v : Block β n} (hv : v ∈ factors (shiftWord y (F k)) n) (hj : j<k) :
    ∃ u ∈ factors x (t*k), ∃ r : Fin B, Record x y F k n (t*k) B j v u r.val := by
  obtain ⟨z,rfl⟩ := (occurs _).mp hv
  obtain ⟨s,hs,l,q⟩ := c.coverOutput k (show F k≤F k+z by omega)
  let i := s-j
  have eq : i+j=s := by unfold i; omega
  have := c.monot (show i≤s by omega)
  have := c.monot (show s+1≤i+k by omega)
  have := w i
  have := w.scale t i
  let r := F k+z-F i
  have er : F i+r=F k+z := by unfold r;omega
  refine ⟨_,found x _ i,⟨r,by omega⟩,⟨i,rfl,?_,by dsimp; rw [eq,er];omega,
    by dsimp;rw [eq,er];omega,by dsimp;omega,by dsimp;omega⟩⟩
  funext h
  simp [block,shiftWord,er,Nat.add_assoc]

theorem position {i' j' : Nat} (eq : Same x i i' m) (hj : j<j') (le : j'≤m)
    (l : F i+r<F (i+j+1)) (l' : F (i'+j')≤F i'+r) : False := by
  have := (c.carry (eq.take (m:=j') le)).1
  have := c.monot (show i+j+1≤i+j' by omega)
  omega

theorem inject {v w : Block β n} {u : Block α m}
    (h : Record x y F k n m B i v u r) (g : Record x y F k n m B j w u r)
    (hi : i<m) (hj : j<m) : i=j ∧ v=w := by
  obtain ⟨a,ha,ya,la,ua,_,ta⟩ := h.witness
  obtain ⟨b,hb,yb,lb,ub,_,_⟩ := g.witness
  have e := block_eq.mp (ha.trans hb.symm)
  have h0 : i=j := by
    rcases Nat.lt_trichotomy i j with z|z|z
    · exact (c.position e z (by omega) ua lb).elim
    · exact z
    exact (c.position e.symm z (by omega) ub la).elim
  exact ⟨h0,ya.symm.trans ((block_eq.mpr ((c.carry e).2.skip r (by omega))).trans yb)⟩

theorem count (w : Box F k A B) (len : B+n≤t*A) (le : k≤t*k) :
    k*p (shiftWord y (F k)) n ≤ p x (t*k)*B := by
  let L := Fin k × ↥(factors (shiftWord y (F k)) n)
  let R := ↥(factors x (t*k)) × Fin B
  have ex (s : L) : ∃ q : R, Record x y F k n (t*k) B s.1.val s.2.val q.1.val q.2.val := by
    obtain ⟨u,h,r,v⟩ := c.record w len s.2.property s.1.isLt
    exact ⟨(⟨u,h⟩,r),v⟩
  let f := fun s => Classical.choose (ex s)
  have inj : Function.Injective f := by
    intro s q e
    have spec (s : L) : Record x y F k n (t*k) B s.1.val s.2.val (f s).1.val (f s).2.val :=
      Classical.choose_spec (ex s)
    have h := spec s
    rw [e] at h
    have := s.1.isLt
    have := q.1.isLt
    obtain ⟨a,b⟩ := c.inject h (spec q) (by omega) (by omega)
    exact Prod.ext (Fin.ext a) (Subtype.ext b)
  simpa only [L,R,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,p] using Fintype.card_le_of_injective f inj
end Code
end Five
end
end

/-! ## Transfer -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}


theorem Delayed.notCosts (h : Delayed y) : ¬ Costs y := by
  intro low
  obtain ⟨_,⟨z⟩⟩ := Point.start h low
  exact z.falseOf h

theorem scaleBound {q P : Nat} (hk : 0<k) (_hb : 0<b)
    (gap : 3*a*B<5*b*A) (limit : b*P≤a*(t*k)) (cnt : k*q≤P*B)
    (range : t*A≤B+n+A) (l : b*m+5*b*(A+B)<t) :
    3*q+m<5*n := by
  have h : b*q≤a*t*B := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have := Nat.mul_le_mul_left b cnt
    have := Nat.mul_le_mul_right B limit
    linarith
  have := Nat.mul_le_mul_right t gap
  have := Nat.mul_le_mul_left (5*b) range
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  linarith

theorem Code.transfer (c : Code x y F) (del : Delayed y) : FiveThirds x := by
  by_contra bad
  have low := costs bad
  unfold FiveThirds at bad
  simp only [not_forall,not_exists,not_and,not_lt] at bad
  obtain ⟨a,b,ab,N,w⟩ := bad
  obtain ⟨k,A,B,hk,ha,box,narrow⟩ := uniform c del low (3*a)
  have gap : 3*a*B<5*b*A := lt_of_lt_of_le narrow (Nat.mul_le_mul_right A ab)
  apply (del.shift (F k)).notCosts
  intro m
  let K := b*m+5*b*(A+B)+N+1
  refine ⟨K*A,?_⟩
  intro n hn
  let t := (B+n)/A+1
  have tk : K<t := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr (by omega))
  have nt : t≤t*k := Nat.le_mul_of_pos_right t hk
  have ht : 0<t := by omega
  have prod : B+n ≤ t*A ∧ t*A ≤ B+n+A := by
    have l := Nat.div_mul_le_self (B+n) A
    have e := Nat.mod_add_div (B+n) A
    rw [Nat.mul_comm] at e
    have := Nat.mod_lt (B+n) ha
    unfold t; rw [Nat.succ_mul];omega
  exact scaleBound hk (by omega) gap (w (t*k) (by unfold K at tk;omega))
    (c.count box prod.1 (Nat.le_mul_of_pos_left _ ht)) prod.2 (by unfold K at tk;omega)
end Five
end
end

/-! ## Window -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {α β : Type} [Fintype α] [Fintype β] {x : Nat → α} {y : Nat → β} {F : Nat → Nat}
variable {i j l k m n r s t a b A B C : Nat}

/-- One finite output string per window starting at each successive
input index. F gives its starting position. Empty strings are allowed,
and the concatenation must be infinite. -/
def Decodes (x : Nat → α) (y : Nat → β) (w : Nat) (ψ : Block α w → List β) :=
  ∃ F : Nat → Nat, F 0=0 ∧ (∀ n, ∃ i, n<F i) ∧ ∀ i,
    F (i+1)=F i+(ψ (block x w i)).length ∧
    ∀ j (h : j<(ψ (block x w i)).length), y (F i+j)=(ψ (block x w i))[j]

def packed (x : Nat → α) (w : Nat) (ψ : Block α w → List β) (i : Nat) :=
  if (ψ (block x w i)).length=0 then none else some (block x w i)

variable {w : Nat} {ψ : Block α w → List β}

theorem Decodes.code (d : Decodes x y w ψ) : ∃ F, Code (packed x w ψ) y F := by
  obtain ⟨F,_,large,h⟩ := d
  refine ⟨F,?_,large,?_,?_⟩
  · intro i j l
    induction j,l using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [(h j).1];omega
  · intro i j eq
    have li := (h i).1
    have lj := (h j).1
    unfold packed at eq
    split at eq <;> split at eq
    · exact ⟨by omega,fun t ht => by omega⟩
    · contradiction
    · contradiction
    have e := Option.some.inj eq
    have same := congrArg ψ e
    have len := congrArg List.length same
    refine ⟨by omega,?_⟩
    intro k hk
    rw [(h i).2 k (by omega),(h j).2 k (by omega)]
    simp [same]
  intro i j hi hj
  have := (h i).1
  have := (h j).1
  unfold packed
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]

theorem packedBound (x : Nat → α) (w : Nat) (ψ : Block α w → List β) (n : Nat) :
    p (packed x w ψ) n≤p x (n+w) := by
  let f : Block α (n+w) → Block (Option (Block α w)) n := fun v t =>
    let u : Block α w := fun j => v ⟨t.val+j.val,by omega⟩
    if (ψ u).length=0 then none else some u
  have sub : factors (packed x w ψ) n ⊆ (factors x (n+w)).image f := by
    intro v hv
    obtain ⟨i,rfl⟩ := (occurs _).mp hv
    refine mem_image.mpr ⟨_,found x _ i,?_⟩
    funext t
    have eq : (fun j : Fin w => block x (n+w) i ⟨t.val+j.val,by omega⟩) =
        block x w (i+t.val) := by
      funext j; simp [block,Nat.add_assoc]
    dsimp only [f]
    rw [eq];rfl
  exact le_trans (card_le_card sub) card_image_le

theorem decode_fiveThirds (d : Decodes x y w ψ) (del : Delayed y) : FiveThirds x := by
  obtain ⟨_,c⟩ := d.code
  have lower := c.transfer del
  by_contra bad
  unfold FiveThirds at bad
  simp only [not_forall,not_exists,not_and,not_lt] at bad
  obtain ⟨a,b,h,N,upper⟩ := bad
  obtain ⟨n,hn,lt⟩ := lower (3*a+5*b) (6*b) (by omega) (N+6*a*w)
  have := Nat.mul_le_mul_left b (packedBound x w ψ n)
  have := upper (n+w) (by omega)
  have := Nat.mul_le_mul_right n h
  linarith
end Five
end
end
