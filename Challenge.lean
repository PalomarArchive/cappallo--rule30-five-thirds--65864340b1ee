module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Palomar statement for Comparator. The proof slot is intentionally empty
in this file. The independently built module Audit supplies the full proof
with these same definitions and theorem statement. -/

open scoped ENNReal Classical
noncomputable section
namespace Rule30Audit

/-- Upper limit of the number of distinct contiguous length-n words divided
by n. Starts are nonnegative and may overlap. The value at zero is immaterial.
The extended nonnegative reals allow infinite upper limits. -/
def slope {A : Type} [Fintype A] (x : ℕ → A) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ =>
    let words := (Finset.univ : Finset (Fin n → A)).filter
      (fun v => ∃ i : ℕ, (fun j : Fin n => x (i + j.val)) = v)
    (words.card : ℝ≥0∞) / n) Filter.atTop

/-- Time series at two fixed adjacent sites, listed from left to right. -/
def readPair (X : ℕ → ℤ → Bool) (i : ℤ) (t : ℕ) :=
  (X t i, X t (i + 1))

/-- Replace the right bit of each pair by the OR of the two bits.
This observation takes values (false,false), (false,true) and (true,true). -/
def readMask (X : ℕ → ℤ → Bool) (i : ℤ) (t : ℕ) :=
  (X t i, X t i || X t (i + 1))

/-- The string produced by window i starts at F i. The output is infinite
    and empty strings are allowed. -/
def produces {A : Type} (z : ℕ → A) (w : ℕ)
    (ψ : (Fin w → A) → List (Bool × Bool)) (y : ℕ → Bool × Bool) :=
  let out := fun i : ℕ => ψ (fun j : Fin w => z (i + j.val))
  ∃ F : ℕ → ℕ, F 0 = 0 ∧ (∀ n, ∃ i, n < F i) ∧ ∀ i,
    F (i + 1) = F i + (out i).length ∧
    ∀ j (h : j < (out i).length), y (F i + j) = (out i)[j]

/-- Corollary 11.3 of Cappallo, First repetitions and two sharp thresholds
for factor complexity. Start Rule 30 on the integer line with a leftmost
black cell and no other restriction on the seed. At any fixed site, both
the adjacent pair and the three-valued observation have upper factor
complexity ratio at least 5/3. The same lower bound holds for any word over
a finite alphabet whose consecutive length-w windows, advancing one position
at a time, emit finite strings concatenating to a tail of the three-valued
observation. Empty strings are allowed. The observation still uses two sites. -/
theorem corollary_11_3 (X : ℕ → ℤ → Bool)
    (step : ∀ t i, X (t + 1) i = xor (X t (i - 1)) (X t i || X t (i + 1)))
    (b : ℤ) (black : X 0 b = true) (left : ∀ j < b, X 0 j = false) (i : ℤ) :
    (5 : ℝ≥0∞) / 3 ≤ slope (readPair X i) ∧
    (5 : ℝ≥0∞) / 3 ≤ slope (readMask X i) ∧
    ∀ {A : Type} [Fintype A] (z : ℕ → A) (cut w : ℕ)
      (ψ : (Fin w → A) → List (Bool × Bool)),
      produces z w ψ (fun t => readMask X i (cut + t)) →
      (5 : ℝ≥0∞) / 3 ≤ slope z := by
  sorry

end Rule30Audit
