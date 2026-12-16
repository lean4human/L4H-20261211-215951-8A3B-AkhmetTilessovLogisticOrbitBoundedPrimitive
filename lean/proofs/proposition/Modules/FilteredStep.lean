import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology

namespace FilteredStep

noncomputable def step (x : ℤ → ℝ) (u : ℝ) : ℝ := x ⌊u⌋

noncomputable def filterStep (x : ℤ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in Iic s, Real.exp (-2 * (s - u)) * step x u

theorem measurable_step (x : ℤ → ℝ) : Measurable (step x) :=
  (measurable_of_countable x).comp Int.measurable_floor

theorem measurable_filterStep (x : ℤ → ℝ) : Measurable (filterStep x) := by
  let f : ℝ × ℝ → ℝ := fun p => Real.exp (-2 * (p.1 - p.2)) * step x p.2
  let cut : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hcut : MeasurableSet cut := measurableSet_le measurable_snd measurable_fst
  have hf : Measurable f :=
    (measurable_const.mul (measurable_fst.sub measurable_snd)).exp.mul
      ((measurable_step x).comp measurable_snd)
  have h := ((hf.indicator hcut).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable
  convert h using 1
  funext s
  rw [filterStep, ← integral_indicator measurableSet_Iic]
  rfl

private theorem integrable_kernel (s : ℝ) :
    IntegrableOn (fun u => Real.exp (-2 * (s - u))) (Iic s) := by
  have e (u : ℝ) : Real.exp (-2 * (s - u)) = Real.exp (-2*s) * Real.exp (2*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [e, IntegrableOn] using
    (integrableOn_exp_mul_Iic (show (0 : ℝ) < 2 by norm_num) s).const_mul (Real.exp (-2*s))

private theorem integral_kernel (s : ℝ) :
    (∫ u in Iic s, Real.exp (-2 * (s - u))) = 1/2 := by
  have e (u : ℝ) : Real.exp (-2 * (s - u)) = Real.exp (-2*s) * Real.exp (2*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [e]
  rw [integral_const_mul, integral_exp_mul_Iic (show (0 : ℝ) < 2 by norm_num)]
  rw [← mul_div_assoc, ← Real.exp_add, show -2*s + 2*s = 0 by ring, Real.exp_zero]

private theorem integrable_input {x : ℤ → ℝ} (h : ∀ n, x n ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    IntegrableOn (fun u => Real.exp (-2 * (s - u)) * step x u) (Iic s) := by
  refine (integrable_kernel s).mono' ?_ (ae_of_all _ ?_)
  · exact (by fun_prop : Measurable (fun u => Real.exp (-2 * (s - u)))).mul
      (measurable_step x) |>.aestronglyMeasurable
  · intro u
    have hp : 0 ≤ step x u := (h _).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (h _).2

theorem bounds {x : ℤ → ℝ} (h : ∀ n, x n ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    filterStep x s ∈ Icc (0 : ℝ) (1/2) := by
  constructor
  · exact integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (h _).1
  · rw [← integral_kernel s, filterStep]
    apply integral_mono (integrable_input h s) (integrable_kernel s)
    intro u
    exact mul_le_of_le_one_right (Real.exp_pos _).le (h _).2

theorem intervalIntegrable {x : ℤ → ℝ} (h : ∀ n, x n ∈ Icc (0 : ℝ) 1)
    (a b : ℝ) : IntervalIntegrable (filterStep x) volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (by simp)
    (measurable_filterStep x).aestronglyMeasurable
  exact ae_of_all _ (fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (bounds h s).1]; exact (bounds h s).2)

theorem step_lower {x : ℤ → ℝ} (h : ∀ n, x n ∈ Icc (0 : ℝ) 1) (n : ℤ)
    (s : ℝ) (hs : s ∈ Icc ((n : ℝ)+1) ((n : ℝ)+2)) :
    Real.exp (-4) * x n ≤ filterStep x s := by
  have hsub : Ico (n : ℝ) ((n : ℝ)+1) ⊆ Iic s := fun _ hu => hu.2.le.trans hs.1
  let k (u : ℝ) := Real.exp (-2 * (s - u)) * step x u
  have hint : IntegrableOn k (Iic s) := integrable_input h s
  have hk : ∀ u, 0 ≤ k u := fun _ => mul_nonneg (Real.exp_pos _).le (h _).1
  have hmono : (∫ u in Ico (n : ℝ) ((n : ℝ)+1), k u) ≤ filterStep x s := by
    exact integral_mono_measure (Measure.restrict_mono hsub le_rfl) (ae_of_all _ hk) hint
  refine le_trans ?_ hmono
  have w (u : ℝ) (hu : u ∈ Ico (n : ℝ) ((n : ℝ)+1)) :
      Real.exp (-4) * x n ≤ k u := by
    have hv := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -4 ≤ -2 * (s-u) by
      linarith [hs.2, hu.1])) (h n).1
    have hf : ⌊u⌋ = n := Int.floor_eq_iff.mpr hu
    simpa [k, step, hf] using hv
  calc
    _ = ∫ _u in Ico (n : ℝ) ((n : ℝ)+1), Real.exp (-4) * x n := by
      simp
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) (hint.mono_set hsub)
      exact (ae_restrict_mem measurableSet_Ico).mono w

end FilteredStep
