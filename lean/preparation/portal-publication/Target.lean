import Mathlib

def wishpool_target_prop : Prop := (
∃ ψ : ℤ → ℝ,
  (∀ i : ℤ, ψ i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i : ℤ, ψ (i + 1) = (98 / 25 : ℝ) * ψ i * (1 - ψ i)) ∧
  (∃ (ζ η : ℕ → ℤ) (ε₀ : ℝ),
    0 < ε₀ ∧ Filter.Tendsto ζ Filter.atTop Filter.atTop ∧
    Filter.Tendsto η Filter.atTop Filter.atTop ∧
    (∀ (i : ℤ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |ψ (i + ζ n) - ψ i| < ε) ∧
    (∀ n : ℕ, ε₀ ≤ |ψ (ζ n + η n) - ψ (η n)|)) ∧
  (let Ω : ℝ → ℝ := fun u => ψ (Int.floor u)
   let Θ : ℝ → ℝ := fun s =>
     MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Iic s))
       (fun u => Real.exp (-2 * (s - u)) * Ω u)
   ∃ M : ℝ, ∀ t : ℝ, |(∫ s in (0 : ℝ)..t, Θ s)| ≤ M)
)
