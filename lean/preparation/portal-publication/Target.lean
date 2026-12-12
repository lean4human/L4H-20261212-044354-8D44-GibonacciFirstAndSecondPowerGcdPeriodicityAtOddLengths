import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a b : ℤ,
    let G : ℕ → ℤ := (Real.fibRec : LinearRecurrence ℤ).mkSol ![a, b]
    let windowGcd : ℕ → ℕ → ℕ := fun e k =>
      Nat.setGcd (Set.range fun t : ℕ =>
        (∑ i ∈ Finset.Icc 1 k, G (t + i) ^ e).natAbs)
    let periodicOnOddLengths : (ℕ → ℕ) → Prop := fun f =>
      ∃ p : ℕ, 0 < p ∧ Even p ∧ ∀ k : ℕ, Odd k → f (k + p) = f k
    (periodicOnOddLengths (windowGcd 1) ↔ True) ∧
      (periodicOnOddLengths (windowGcd 2) ↔ True)
