module

public import FiveThirds

@[expose] public section

/- A short statement of Corollary 11.3 for readers auditing the public claim.
   All definitions in the statement are given here, using only Mathlib.
   The proof connects this formulation to the checked formalization. -/
open scoped ENNReal Classical
noncomputable section
namespace Rule30Audit

def slope {A : Type} [Fintype A] (x : ℕ → A) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ =>
    let words := (Finset.univ : Finset (Fin n → A)).filter
      (fun v => ∃ i : ℕ, (fun j : Fin n => x (i + j.val)) = v)
    (words.card : ℝ≥0∞) / n) Filter.atTop

def readPair (X : ℕ → ℤ → Bool) (i : ℤ) (t : ℕ) :=
  (X t i, X t (i + 1))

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

theorem corollary_11_3 (X : ℕ → ℤ → Bool)
    (step : ∀ t i, X (t + 1) i = xor (X t (i - 1)) (X t i || X t (i + 1)))
    (b : ℤ) (black : X 0 b = true) (left : ∀ j < b, X 0 j = false) (i : ℤ) :
    (5 : ℝ≥0∞) / 3 ≤ slope (readPair X i) ∧
    (5 : ℝ≥0∞) / 3 ≤ slope (readMask X i) ∧
    ∀ {A : Type} [Fintype A] (z : ℕ → A) (cut w : ℕ)
      (ψ : (Fin w → A) → List (Bool × Bool)),
      produces z w ψ (fun t => readMask X i (cut + t)) →
      (5 : ℝ≥0∞) / 3 ≤ slope z := by
  have agree : X = Five.evol (X 0) := by
    funext t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext j
      rw [step, ih]
      rfl
  have result := Five.rule30_five_thirds black left i
  rw [agree]
  exact ⟨result.2.1, result.1, result.2.2⟩

#print axioms corollary_11_3
end Rule30Audit

