import Target
import FilteredStep

open MeasureTheory Set Filter
open scoped Topology

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨ψ, hbox, _, ⟨ζ, η, e, epos, hζ, hη, _, hsep⟩, M, hM⟩ := h
  let Θ := FilteredStep.filterStep ψ
  let A (n : ℕ) := ∫ s in (0 : ℝ)..(n : ℝ), Θ s
  have addInterval (n m : ℕ) :
      A n + (∫ s in (n : ℝ)..(m : ℝ), Θ s) = A m :=
    intervalIntegral.integral_add_adjacent_intervals
      (FilteredStep.intervalIntegrable hbox 0 n) (FilteredStep.intervalIntegrable hbox n m)
  have mono : Monotone A := by
    intro n m hnm
    have hp : 0 ≤ ∫ s in (n : ℝ)..(m : ℝ), Θ s :=
      intervalIntegral.integral_nonneg (by exact_mod_cast hnm)
        (fun s _ => (FilteredStep.bounds hbox s).1)
    linarith [addInterval n m]
  have bdd : BddAbove (range A) := ⟨M, by
    rintro _ ⟨n, rfl⟩
    exact (le_abs_self (A n)).trans (hM n)⟩
  have hA := tendsto_atTop_ciSup mono bdd
  have hgaps : Tendsto (fun n : ℕ => A (n+2) - A (n+1)) atTop (nhds 0) := by
    simpa only [sub_self, Function.comp_apply] using
      (hA.comp (tendsto_add_atTop_nat 2)).sub (hA.comp (tendsto_add_atTop_nat 1))
  have key (n : ℕ) : Real.exp (-4) * ψ n ≤ A (n+2) - A (n+1) := by
    have hmono :
        (∫ _s in ((n : ℝ)+1)..((n : ℝ)+2), Real.exp (-4) * ψ (n : ℤ)) ≤
          ∫ s in ((n : ℝ)+1)..((n : ℝ)+2), Θ s := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const) (FilteredStep.intervalIntegrable hbox _ _)
      intro s hs
      exact FilteredStep.step_lower hbox (n : ℤ) s (by exact_mod_cast hs)
    have hwidth : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [intervalIntegral.integral_const, hwidth, one_smul] at hmono
    have heq := addInterval (n+1) (n+2)
    push_cast at heq
    linarith
  have hsqueeze : Tendsto (fun n : ℕ => Real.exp (-4) * ψ n) atTop (nhds 0) :=
    squeeze_zero (fun n => mul_nonneg (Real.exp_pos _).le (hbox n).1) key hgaps
  have hzero : Tendsto (fun n : ℕ => ψ n) atTop (nhds 0) := by
    have hscaled := hsqueeze.div_const (Real.exp (-4))
    convert hscaled using 1
    · funext n
      field_simp [Real.exp_ne_zero]
    · simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero (e / 2) (by positivity)
  have small (i : ℤ) (hi : (N : ℤ) ≤ i) : |ψ i| < e / 2 := by
    have hi₀ : 0 ≤ i := (Int.natCast_nonneg N).trans hi
    have hN' : N ≤ i.toNat := by omega
    simpa [Real.dist_eq, Int.toNat_of_nonneg hi₀] using hN i.toNat hN'
  have eventuallySmall : ∀ᶠ n in (atTop : Filter ℕ), (N : ℤ) ≤ η n :=
    hη.eventually (eventually_ge_atTop (N : ℤ))
  have eventuallyPos : ∀ᶠ n in (atTop : Filter ℕ), (0 : ℤ) ≤ ζ n :=
    hζ.eventually (eventually_ge_atTop (0 : ℤ))
  obtain ⟨n, hn, hzn⟩ := (eventuallySmall.and eventuallyPos).exists
  have h1 := small (η n) hn
  have h2 := small (ζ n + η n) (by omega)
  have htri := abs_sub_le (ψ (ζ n + η n)) (0 : ℝ) (ψ (η n))
  rw [sub_zero, zero_sub, abs_neg] at htri
  linarith [hsep n]
