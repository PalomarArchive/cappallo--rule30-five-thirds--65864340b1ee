module

public import FiveThirds.Decoding
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped ENNReal
open Filter
noncomputable section
namespace Five

variable {α : Type} [Fintype α] {x : Nat → α}

/-- The upper factor-complexity slope. The extended reals include
infinite upper limits. The term at n = 0 does not affect the limit. -/
def rho (x : Nat → α) : ℝ≥0∞ :=
  limsup (fun n : Nat => (p x n : ℝ≥0∞) / n) atTop

theorem FiveThirds.limsup (h : FiveThirds x) : 5/3 ≤ rho x := by
  unfold rho
  rw [limsup_eq_iInf_iSup_of_nat]
  apply le_iInf
  intro N
  let z : ℝ≥0∞ := ⨆ n ≥ N, (p x n : ℝ≥0∞) / n
  change 5/3 ≤ z
  by_contra! small
  have fin : (5/3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have zfin := ne_top_of_lt (lt_of_lt_of_le small le_top)
  have r := (ENNReal.toReal_lt_toReal zfin fin).mpr small
  norm_num [ENNReal.toReal_div] at r
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr r)
  have lt := (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp hk
  obtain ⟨n,hn,g⟩ := h (5*k+4) (3*k+3) (by omega) N
  have le : (p x n : ℝ≥0∞)/n ≤ z :=
    le_iSup_of_le n (le_iSup_of_le (by omega : n≥N) le_rfl)
  have rr := ENNReal.toReal_mono zfin le
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at rr
  have po : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have u := (div_le_iff₀ po).mp rr
  have t : ((5:ℝ)*k+4)*n < (3*k+3)*(p x n:ℝ) := by exact_mod_cast g
  have v := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (3:ℝ)*k+3)
  have w := mul_lt_mul_of_pos_right lt po
  linarith
end Five
