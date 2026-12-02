import OMAReductions.R_mo_313999_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral

-- Step mo-313999.R1.H2: hypothesis H2 of reduction mo-313999.R1
-- Credit: @Yukinoa111
-- Proof of `(p_{K+1} - p_K) / p_K -> 0` via the Wiener-Ikehara / Fejer-kernel
-- analytic proof of the Prime Number Theorem (`ψ(x)/x -> 1 -> θ(x)/x -> 1`).

namespace OMA.P_mo_313999_R1_H2

open Filter Topology Set MeasureTheory Complex ArithmeticFunction
open scoped Nat.Prime

/-! ### Part 1: Holomorphic continuation of `-(ζ'/ζ)(1+z)/(1+z) - 1/z` to `Re z ≥ 0` -/

/-- `(s - 1) * ζ(s)` expressed globally without singularity at `s = 1`. -/
private noncomputable def zetaResidue (s : ℂ) : ℂ :=
  ((s - 1) * (s * completedRiemannZeta₀ s - 1) + s) /
    (2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1))

private lemma zetaResidue_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaResidue s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_mul_completedRiemannZeta₀ s, zetaResidue]
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  field_simp [h1]
  ring

private lemma zetaResidue_one : zetaResidue 1 = 1 := by
  unfold zetaResidue
  have hhalf : ((1 : ℂ) / 2) ≠ 0 := by norm_num
  have hgam : Complex.Gamma ((1 : ℂ) / 2 + 1) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2) :=
    Complex.Gamma_add_one (1 / 2 : ℂ) hhalf
  have hden : 2 * (Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma ((1 : ℂ) / 2 + 1) = 1 := by
    rw [hgam]
    have h1 : 2 * (Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * ((1 / 2 : ℂ) * Complex.Gamma (1 / 2)) =
        Complex.Gammaℝ 1 := by
      rw [Complex.Gammaℝ_def]
      ring
    rw [h1, Complex.Gammaℝ_one]
  simp only [sub_self, zero_mul, zero_add, hden, div_one]

private lemma zetaResidue_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : zetaResidue s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, zetaResidue_one]
    exact one_ne_zero
  · rw [zetaResidue_eq_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

private lemma half_add_one_ne_neg_nat {s : ℂ} (hs : -1 < s.re) (m : ℕ) :
    s / 2 + 1 ≠ -(m : ℂ) := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [add_re, div_ofNat_re, one_re, neg_re, natCast_re] at hre
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma differentiableAt_zetaResidue {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ zetaResidue s := by
  unfold zetaResidue
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ => (w - 1) * (w * completedRiemannZeta₀ w - 1) + w) s := by
    have h0 := differentiable_completedZeta₀ s
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      ((differentiableAt_id.mul h0).sub (differentiableAt_const 1))).add differentiableAt_id
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
    have hexp : DifferentiableAt ℂ (fun w : ℂ => -w / 2) s :=
      differentiableAt_id.neg.div_const 2
    exact hexp.const_cpow (Or.inl hpi)
  have hgam : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2 + 1)) s := by
    have hlin : DifferentiableAt ℂ (fun w : ℂ => w / 2 + 1) s :=
      (differentiableAt_id.div_const 2).add (differentiableAt_const 1)
    exact (Complex.differentiableAt_Gamma (s / 2 + 1) (half_add_one_ne_neg_nat hs)).comp s hlin
  have hden : DifferentiableAt ℂ
      (fun w : ℂ => 2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1)) s :=
    ((differentiableAt_const 2).mul hpow).mul hgam
  have hden_ne : 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
    · exact cpow_ne_zero_iff.mpr (Or.inl hpi)
    · exact Complex.Gamma_ne_zero (half_add_one_ne_neg_nat hs)
  exact hnum.div hden hden_ne

private lemma analyticAt_zetaResidue {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ zetaResidue s := by
  have hopen : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ zetaResidue {w : ℂ | -1 < w.re} :=
    fun w hw => (differentiableAt_zetaResidue hw).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen s hs

/-- Analytic continuation of `LSeries Λ (1 + z) / (1 + z) - 1 / z` to `Re z ≥ 0`. -/
private noncomputable def H (z : ℂ) : ℂ :=
  -deriv zetaResidue (1 + z) / ((1 + z) * zetaResidue (1 + z)) - 1 / (1 + z)

private lemma analyticAt_H {z : ℂ} (hz : 0 ≤ z.re) : AnalyticAt ℂ H z := by
  have hs_re : 1 ≤ (1 + z).re := by simp; linarith
  have hs_gt : -1 < (1 + z).re := by linarith
  have hshift : AnalyticAt ℂ (fun w : ℂ => 1 + w) z :=
    analyticAt_const.add analyticAt_id
  have hzr : AnalyticAt ℂ (fun w : ℂ => zetaResidue (1 + w)) z :=
    (analyticAt_zetaResidue hs_gt).comp hshift
  have hdzr : AnalyticAt ℂ (fun w : ℂ => deriv zetaResidue (1 + w)) z :=
    (analyticAt_zetaResidue hs_gt).deriv.comp hshift
  have h1z : (1 + z : ℂ) ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp at hre
    linarith
  have hden_ne : (1 + z) * zetaResidue (1 + z) ≠ 0 :=
    mul_ne_zero h1z (zetaResidue_ne_zero hs_re)
  exact (hdzr.neg.div (hshift.mul hzr) hden_ne).sub (analyticAt_const.div hshift h1z)

private lemma continuousOn_H : ContinuousOn H {z : ℂ | 0 ≤ z.re} :=
  fun _ hz => (analyticAt_H hz).continuousAt.continuousWithinAt

private lemma H_eq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    H z = LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (1 + z) / (1 + z) - 1 / z := by
  set s : ℂ := 1 + z
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs1 : s ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [s] at hre
    linarith
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq] at hz
    simp at hz
  have hs0 : s ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [s] at hre
    linarith
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hev : zetaResidue =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
    exact zetaResidue_eq_of_ne_one hw
  have hderiv : deriv zetaResidue s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := hd1.mul hd2
    simpa [one_mul] using hmul.deriv
  have hL : LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  have hs_sub : s - 1 = z := by simp [s]
  unfold H
  change -deriv zetaResidue s / (s * zetaResidue s) - 1 / s =
    LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s / s - 1 / z
  rw [hderiv, zetaResidue_eq_of_ne_one hs1, hL, hs_sub]
  field_simp [hs0, hz0, hζ_ne]
  ring

/-! ### Part 2: Laplace transform representation of `H z` for `Re z > 0` -/

private noncomputable def psiScaled (u : ℝ) : ℝ :=
  Real.exp (-u) * Chebyshev.psi (Real.exp u)

private lemma psiScaled_nonneg (u : ℝ) : 0 ≤ psiScaled u :=
  mul_nonneg (Real.exp_nonneg _) (Chebyshev.psi_nonneg _)

private lemma psiScaled_le (u : ℝ) : psiScaled u ≤ Real.log 4 + 4 := by
  unfold psiScaled
  have h := Chebyshev.psi_le_const_mul_self (Real.exp_nonneg u)
  calc
    Real.exp (-u) * Chebyshev.psi (Real.exp u)
        ≤ Real.exp (-u) * ((Real.log 4 + 4) * Real.exp u) := by
          gcongr
    _ = Real.log 4 + 4 := by
          rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]
          simp

private lemma measurable_psiScaled : Measurable psiScaled := by
  unfold psiScaled
  have h1 : Measurable (fun u : ℝ => Real.exp (-u)) := (Real.continuous_exp.comp continuous_neg).measurable
  have h2 : Measurable (fun u : ℝ => Chebyshev.psi (Real.exp u)) :=
    Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
  exact h1.mul h2

private lemma integral_exp_neg_mul_Ioi {c : ℂ} (hc : 0 < c.re) (a : ℝ) :
    ∫ u in Ioi a, Complex.exp (-c * (u : ℂ)) = Complex.exp (-c * (a : ℂ)) / c := by
  have h := integral_exp_mul_complex_Ioi (a := -c) (by simpa using hc) a
  simpa [div_neg, neg_div] using h

private lemma integral_vonMangoldt_term {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ),
      (if 1 ≤ n ∧ Real.log (n : ℝ) ≤ u then ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) else 0) =
    LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s n / s := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hset :
      (fun u : ℝ => if 1 ≤ n ∧ Real.log (n : ℝ) ≤ u
        then ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) else 0) =
      (Ici (Real.log (n : ℝ))).indicator (fun u : ℝ => ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u)) := by
    ext u
    simp [Set.indicator, hn1]
  rw [hset, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hinter : Ioi (0 : ℝ) ∩ Ici (Real.log (n : ℝ)) =
      if n = 1 then Ioi (0 : ℝ) else Ici (Real.log (n : ℝ)) := by
    split_ifs with h1
    · subst h1
      ext u
      simp only [mem_inter_iff, mem_Ioi, mem_Ici, Nat.cast_one, Real.log_one,
        and_iff_left_iff_imp]
      exact le_of_lt
    · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      ext u
      simp only [mem_inter_iff, mem_Ioi, mem_Ici, and_iff_right_iff_imp]
      intro hu
      linarith
  have hmeas_eq :
      ∫ u in Ioi (0 : ℝ) ∩ Ici (Real.log (n : ℝ)), ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) =
      ∫ u in Ioi (Real.log (n : ℝ)), ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) := by
    rw [hinter]
    split_ifs with h1
    · subst h1; simp
    · exact MeasureTheory.integral_Ici_eq_integral_Ioi
  rw [hmeas_eq, MeasureTheory.integral_const_mul,
    integral_exp_neg_mul_Ioi (by linarith : 0 < s.re)]
  simp only [LSeries.term, hn, ↓reduceIte]
  have hexp : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg,
      ← Complex.ofReal_natCast, Complex.ofReal_log hpos.le]
    congr 1
    ring
  rw [hexp]
  change ((Λ n : ℝ) : ℂ) * (((n : ℂ) ^ s)⁻¹ / s) = ((Λ n : ℝ) : ℂ) / (n : ℂ) ^ s / s
  ring

private lemma tsum_vonMangoldt_indicator {s : ℂ} (u : ℝ) :
    ∑' n : ℕ, (if 1 ≤ n ∧ Real.log (n : ℝ) ≤ u then ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) else 0) =
      ((Chebyshev.psi (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) := by
  have hfin : ∀ n : ℕ, n ∉ Finset.Ioc 0 ⌊Real.exp u⌋₊ →
      (if 1 ≤ n ∧ Real.log (n : ℝ) ≤ u then ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    rintro ⟨h1, hlog⟩
    apply hn
    rw [Finset.mem_Ioc]
    refine ⟨by omega, ?_⟩
    rw [Nat.le_floor_iff (Real.exp_nonneg u)]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1
    rwa [← Real.log_le_iff_le_exp hpos]
  rw [tsum_eq_sum hfin, Chebyshev.psi]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Ioc] at hn
  have h1 : 1 ≤ n := by omega
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1
  have hle : (n : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_nonneg u)).mp hn.2
  have hlog : Real.log (n : ℝ) ≤ u := (Real.log_le_iff_le_exp hpos).mpr hle
  simp [h1, hlog]

private lemma integral_psi_exp_eq {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Ioi (0 : ℝ), ((Chebyshev.psi (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) =
      LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s / s := by
  let F : ℕ → ℝ → ℂ := fun n u =>
    if 1 ≤ n ∧ Real.log (n : ℝ) ≤ u then ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u) else 0
  have hs_pos : 0 < s.re := by linarith
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hset : F n = (Ici (Real.log (n : ℝ))).indicator
        (fun u : ℝ => ((Λ n : ℝ) : ℂ) * Complex.exp (-s * u)) := by
      ext u; simp [F, Set.indicator, hn1]
    rw [hset]
    exact ((integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs_pos) 0).const_mul _).indicator
      measurableSet_Ici
  have hnorm_sum : Summable (fun n : ℕ => ∫ u in Ioi (0 : ℝ), ‖F n u‖) := by
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    refine (hL.mul_left (1 / s.re)).of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hset : (fun u : ℝ => ‖F n u‖) =
        (Ici (Real.log (n : ℝ))).indicator (fun u : ℝ => Λ n * Real.exp (-s.re * u)) := by
      ext u
      by_cases hlog : Real.log (n : ℝ) ≤ u
      · simp [F, hn1, hlog, Complex.norm_exp,
          abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
      · simp [F, hn1, hlog]
    rw [hset, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hle_int :
        ∫ u in Ioi (0 : ℝ) ∩ Ici (Real.log (n : ℝ)), Λ n * Real.exp (-s.re * u) ≤
        ∫ u in Ici (Real.log (n : ℝ)), Λ n * Real.exp (-s.re * u) := by
      apply MeasureTheory.setIntegral_mono_set
      · exact MeasureTheory.IntegrableOn.congr_set_ae
          ((integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) _).const_mul _) Ioi_ae_eq_Ici.symm
      · exact Eventually.of_forall fun u => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _)
      · exact Eventually.of_forall inter_subset_right
    have heq_int :
        ∫ u in Ici (Real.log (n : ℝ)), Λ n * Real.exp (-s.re * u) =
        (1 / s.re) * ‖LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s n‖ := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (a := -s.re) (by linarith)]
      have hexp : Real.exp (-s.re * Real.log (n : ℝ)) = ((n : ℝ) ^ s.re)⁻¹ := by
        rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
        congr 1; ring
      rw [hexp]
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos hn1]
      field_simp [hs_pos.ne']
    exact hle_int.trans heq_int.le
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hnorm_sum
  have hpt : ∀ u ∈ Ioi (0 : ℝ), (∑' n : ℕ, F n u) =
      ((Chebyshev.psi (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) :=
    fun u _ => tsum_vonMangoldt_indicator u
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt, ← hswap]
  simp_rw [F, integral_vonMangoldt_term hs, tsum_div_const, LSeries]

private lemma H_eq_laplace {z : ℂ} (hz : 0 < z.re) :
    H z = ∫ u in Ioi (0 : ℝ), (((psiScaled u - 1 : ℝ) : ℂ) * Complex.exp (-z * u)) := by
  have hs : 1 < (1 + z).re := by simp; linarith
  rw [H_eq_of_re_pos hz, ← integral_psi_exp_eq hs]
  have h1z : (1 : ℂ) / z = ∫ u in Ioi (0 : ℝ), Complex.exp (-z * u) := by
    rw [integral_exp_neg_mul_Ioi hz 0]
    simp
  rw [h1z]
  have hint1 : IntegrableOn
      (fun u : ℝ => ((Chebyshev.psi (Real.exp u) : ℝ) : ℂ) * Complex.exp (-(1 + z) * u))
      (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ => ((Chebyshev.psi (Real.exp u) : ℝ) : ℂ) * Complex.exp (-(1 + z) * u))
        (volume.restrict (Ioi 0)) := by
      have hm1 : Measurable (fun u : ℝ => ((Chebyshev.psi (Real.exp u) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)
      have hm2 : Measurable (fun u : ℝ => Complex.exp (-(1 + z) * u)) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
      exact (hm1.mul hm2).aestronglyMeasurable
    refine ((integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul (Real.log 4 + 4)).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
      Complex.norm_exp]
    have hre : (-(1 + z) * (u : ℂ)).re = -u + (-z.re * u) := by
      simp [add_mul]; ring
    rw [hre, Real.exp_add, ← mul_assoc, mul_comm (Chebyshev.psi _)]
    have hps : psiScaled u ≤ Real.log 4 + 4 := psiScaled_le u
    unfold psiScaled at hps
    gcongr
  have hint2 : IntegrableOn (fun u : ℝ => Complex.exp (-z * u)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  rw [← MeasureTheory.integral_sub hint1 hint2]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hexp : Complex.exp (-(1 + z) * (u : ℂ)) = (Real.exp (-u) : ℂ) * Complex.exp (-z * u) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp]
  unfold psiScaled
  push_cast
  ring

/-! ### Part 3: Fejér kernel `K0` and its Fourier transform -/

private noncomputable def K0 (v : ℝ) : ℝ :=
  if v = 0 then 2 else 2 * (Real.sin v) ^ 2 / v ^ 2

private lemma K0_nonneg (v : ℝ) : 0 ≤ K0 v := by
  unfold K0
  split_ifs
  · norm_num
  · positivity

private lemma K0_le_two (v : ℝ) : K0 v ≤ 2 := by
  unfold K0
  split_ifs with hv
  · exact le_rfl
  · have hsin : (Real.sin v) ^ 2 ≤ v ^ 2 := sq_le_sq.mpr (Real.abs_sin_le_abs (x := v))
    have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    rw [div_le_iff₀ hv2]
    linarith

private lemma K0_le_bound (v : ℝ) : K0 v ≤ 4 * (1 + v ^ 2)⁻¹ := by
  have h1 : 0 < 1 + v ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  by_cases hv : |v| ≤ 1
  · have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
    have hk := K0_le_two v
    have hnn := K0_nonneg v
    nlinarith
  · push Not at hv
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv; linarith
    have hv2 : 1 < v ^ 2 := by nlinarith [sq_abs v]
    have hsin : (Real.sin v) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_le_one v]
    have hk : K0 v ≤ 2 / v ^ 2 := by
      unfold K0
      rw [if_neg hv0]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg v)
    have hmul : K0 v * v ^ 2 ≤ 2 := by
      rwa [le_div_iff₀ (sq_pos_of_ne_zero hv0)] at hk
    have hnn := K0_nonneg v
    nlinarith

private lemma measurable_K0 : Measurable K0 := by
  unfold K0
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.mul ((Real.continuous_sin.measurable).pow_const 2)).div
    (measurable_id.pow_const 2)

private lemma K0_integrable : Integrable K0 volume := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono' measurable_K0.aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (K0_nonneg v)]
    exact K0_le_bound v

private noncomputable def I0 : ℝ := ∫ v : ℝ, K0 v

private lemma I0_pos : 0 < I0 := by
  unfold I0
  have hsub : ∫ v in Icc (1 / 2 : ℝ) 1, K0 v ≤ ∫ v : ℝ, K0 v :=
    MeasureTheory.setIntegral_le_integral K0_integrable (Eventually.of_forall K0_nonneg)
  have hlow : ∀ v ∈ Icc (1 / 2 : ℝ) 1, 2 * (Real.sin (1 / 2)) ^ 2 ≤ K0 v := by
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hv1 : v ≤ 1 := hv.2
    have hsin_le : Real.sin (1 / 2) ≤ Real.sin v := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_gt_three]
      · linarith [Real.pi_gt_three]
      · exact hv.1
    have hsin_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsq : (Real.sin (1 / 2)) ^ 2 ≤ (Real.sin v) ^ 2 := by nlinarith
    have hv2_le : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
    unfold K0
    rw [if_neg hv0]
    rw [le_div_iff₀ hv2_pos]
    nlinarith
  have hconst : ∫ _v in Icc (1 / 2 : ℝ) 1, (2 * (Real.sin (1 / 2)) ^ 2) =
      (Real.sin (1 / 2)) ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hmono : ∫ _v in Icc (1 / 2 : ℝ) 1, (2 * (Real.sin (1 / 2)) ^ 2) ≤
      ∫ v in Icc (1 / 2 : ℝ) 1, K0 v := by
    apply MeasureTheory.setIntegral_mono_on
    · exact integrableOn_const (by simp)
    · exact K0_integrable.integrableOn
    · exact measurableSet_Icc
    · exact hlow
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith [sq_pos_of_pos hsin_pos]

private lemma fejer_real_integral {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    ∫ t in (0 : ℝ)..(2 * lam), (1 - t / (2 * lam)) * (2 * Real.cos (t * y)) =
      lam * K0 (lam * y) := by
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, Real.cos_zero, mul_one, K0, ↓reduceIte]
    let F : ℝ → ℝ := fun t => 2 * t - t ^ 2 / (2 * lam)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * lam),
        HasDerivAt F ((1 - t / (2 * lam)) * 2) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * lam)) (2 * t / (2 * lam)) t := by
        simpa using ((hasDerivAt_pow 2 t).div_const (2 * lam))
      exact (h1.sub h2).congr_deriv (by field_simp [hlam.ne'])
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t / (2 * lam)) * 2) volume 0 (2 * lam) :=
      ((continuous_const.sub (continuous_id.div_const _)).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    field_simp [hlam.ne']
    ring
  · have hly : lam * y ≠ 0 := mul_ne_zero hlam.ne' hy
    let F : ℝ → ℝ := fun t =>
      2 * (1 - t / (2 * lam)) * Real.sin (t * y) / y - Real.cos (t * y) / (lam * y ^ 2)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * lam),
        HasDerivAt F ((1 - t / (2 * lam)) * (2 * Real.cos (t * y))) t := by
      intro t _
      have hlin : HasDerivAt (fun t : ℝ => t * y) y t := by
        simpa using (hasDerivAt_id t).mul_const y
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * y)) (Real.cos (t * y) * y) t :=
        hlin.sin
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * y)) (-Real.sin (t * y) * y) t :=
        hlin.cos
      have hw : HasDerivAt (fun t : ℝ => 2 * (1 - t / (2 * lam))) (-(1 / lam)) t := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t / (2 * lam)) (0 - 1 / (2 * lam)) t :=
          (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (2 * lam))
        exact (hsub.const_mul 2).congr_deriv (by field_simp [hlam.ne']; ring)
      have hterm1 := (hw.mul hsin).div_const y
      have hterm2 := hcos.div_const (lam * y ^ 2)
      exact (hterm1.sub hterm2).congr_deriv (by field_simp [hlam.ne', hy]; ring)
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t / (2 * lam)) * (2 * Real.cos (t * y)))
        volume 0 (2 * lam) :=
      ((continuous_const.sub (continuous_id.div_const _)).mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    unfold K0
    rw [if_neg hly]
    have h2 : 2 * lam * y = 2 * (lam * y) := by ring
    have hcos2 : Real.cos (2 * (lam * y)) = 1 - 2 * (Real.sin (lam * y)) ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (lam * y)]
    rw [h2, hcos2]
    simp only [zero_mul, Real.sin_zero, Real.cos_zero, mul_zero, zero_div, sub_zero, mul_one]
    field_simp [hlam.ne', hy]
    ring

private lemma fejer_integral {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    ∫ t in Icc (-2 * lam) (2 * lam),
      (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y)) =
    ((lam * K0 (lam * y) : ℝ) : ℂ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
  have hcont : Continuous
      (fun t : ℝ => (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y))) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const _))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-2 * lam) 0) (hcont.intervalIntegrable 0 (2 * lam))]
  have hleft :
      ∫ t in (-2 * lam)..0, (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y)) =
      ∫ t in (0 : ℝ)..(2 * lam), (((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * t * y))) := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * t * y))))
      (a := -2 * lam) (b := 0)
    rw [neg_zero, show -(-2 * lam) = 2 * lam by ring] at hneg
    calc
      ∫ t in (-2 * lam)..0, (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y))
          = ∫ t in (-2 * lam)..0, (((1 - |(-t)| / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (-t : ℝ) * y))) := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            simp only [abs_neg, ofReal_neg]
            congr 2; ring
      _ = ∫ t in (0 : ℝ)..(2 * lam), (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * t * y))) := hneg
      _ = ∫ t in (0 : ℝ)..(2 * lam), (((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * t * y))) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * lam)] at ht
            simp [abs_of_nonneg ht.1]
  have hright :
      ∫ t in (0 : ℝ)..(2 * lam), (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y)) =
      ∫ t in (0 : ℝ)..(2 * lam), (((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * lam)] at ht
    simp [abs_of_nonneg ht.1]
  rw [hleft, hright]
  have hint1 : IntervalIntegrable
      (fun t : ℝ => (((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * t * y))))
      volume 0 (2 * lam) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const _))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ => (((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y)))
      volume 0 (2 * lam) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const _))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hint1 hint2]
  have hsum : ∀ t : ℝ,
      (((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (-(Complex.I * t * y)) +
        ((1 - t / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y)) =
      (((1 - t / (2 * lam)) * (2 * Real.cos (t * y)) : ℝ) : ℂ) := by
    intro t
    have hcos : Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) +
        Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) = ((2 * Real.cos (t * y) : ℝ) : ℂ) := by
      have h1 : Complex.cos ((t * y : ℝ) : ℂ) =
          (Complex.exp (Complex.I * ((t * y : ℝ) : ℂ)) +
            Complex.exp (-(Complex.I * ((t * y : ℝ) : ℂ)))) / 2 := by
        rw [Complex.cos, mul_comm ((t * y : ℝ) : ℂ) Complex.I, neg_mul,
          mul_comm ((t * y : ℝ) : ℂ) Complex.I]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, h1]
      have heq1 : Complex.I * ((t * y : ℝ) : ℂ) = Complex.I * (t : ℂ) * (y : ℂ) := by
        push_cast; ring
      rw [heq1]
      ring
    rw [← mul_add, hcos, ← Complex.ofReal_mul]
  simp_rw [hsum]
  rw [intervalIntegral.integral_ofReal, fejer_real_integral hlam y]

/-! ### Part 4: Fubini, limit `ε → 0⁺`, and integration by parts (`x → ∞`) -/

private lemma K0_shift_scale_integrable {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Integrable (fun u : ℝ => lam * K0 (lam * (x - u))) volume := by
  have h1 : Integrable (fun w : ℝ => K0 (lam * w)) volume :=
    K0_integrable.comp_mul_left' hlam.ne'
  have h2 : Integrable (fun u : ℝ => K0 (lam * (x - u))) volume := by
    have hsub := h1.comp_sub_left x
    exact hsub
  exact h2.const_mul lam

private lemma fubini_fejer_eq {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (x : ℝ) :
    ∫ t in Icc (-2 * lam) (2 * lam),
      (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H ((ε : ℂ) + Complex.I * t) *
        Complex.exp (Complex.I * x * t)) =
    ∫ u in Ioi (0 : ℝ),
      ((((psiScaled u - 1) * Real.exp (-ε * u) * (lam * K0 (lam * (x - u))) : ℝ) : ℂ)) := by
  let μ := volume.restrict (Icc (-2 * lam) (2 * lam))
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℂ := fun p =>
    (((1 - |p.1| / (2 * lam) : ℝ) : ℂ) * (((psiScaled p.2 - 1 : ℝ) : ℂ) *
      Complex.exp (-((ε : ℂ) + Complex.I * p.1) * p.2)) * Complex.exp (Complex.I * x * p.1))
  have hF_int : Integrable F (μ.prod ν) := by
    have hmeas : AEStronglyMeasurable F (μ.prod ν) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => ((1 - |p.1| / (2 * lam) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (measurable_const.sub ((continuous_abs.measurable.comp measurable_fst).div_const _))
      have hm2 : Measurable (fun p : ℝ × ℝ => ((psiScaled p.2 - 1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((measurable_psiScaled.comp measurable_snd).sub measurable_const)
      have hm3 : Measurable (fun p : ℝ × ℝ => Complex.exp (-((ε : ℂ) + Complex.I * p.1) * p.2)) :=
        Complex.continuous_exp.measurable.comp
          (((measurable_const.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).neg).mul
            (Complex.continuous_ofReal.measurable.comp measurable_snd))
      have hm4 : Measurable (fun p : ℝ × ℝ => Complex.exp (Complex.I * x * p.1)) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
      exact ((hm1.mul (hm2.mul hm3)).mul hm4).aestronglyMeasurable
    have hdom1 : Integrable (fun _t : ℝ => (1 : ℝ)) μ :=
      integrableOn_const (by simp)
    have hdom2 : Integrable (fun u : ℝ => (Real.log 4 + 5) * Real.exp (-ε * u)) ν :=
      (integrableOn_exp_mul_Ioi (a := -ε) (by linarith) 0).const_mul _
    refine (hdom1.mul_prod hdom2).mono' hmeas ?_
    have hmem : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ Icc (-2 * lam) (2 * lam) ∧ p.2 ∈ Ioi (0 : ℝ) := by
      have h1 : ∀ᵐ t ∂μ, t ∈ Icc (-2 * lam) (2 * lam) := ae_restrict_mem measurableSet_Icc
      have h2 : ∀ᵐ u ∂ν, u ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Ioi)).mpr
        (h1.mono fun t ht => h2.mono fun u hu => ⟨ht, hu⟩)
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp, Complex.norm_exp]
    have habs_t : |p.1| ≤ 2 * lam := abs_le.mpr ⟨by linarith [hp1.1], hp1.2⟩
    have hw_bound : ‖1 - |p.1| / (2 * lam)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · have : 0 ≤ |p.1| / (2 * lam) := div_nonneg (abs_nonneg _) (by linarith)
        linarith
      · rw [sub_nonneg, div_le_one (by linarith)]
        exact habs_t
    have hpsi_bound : ‖psiScaled p.2 - 1‖ ≤ Real.log 4 + 5 := by
      rw [Real.norm_eq_abs, abs_le]
      have hnn := psiScaled_nonneg p.2
      have hle := psiScaled_le p.2
      have hlog_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> linarith
    have hre1 : (-((ε : ℂ) + Complex.I * p.1) * p.2).re = -ε * p.2 := by simp
    have hre2 : (Complex.I * (x : ℂ) * (p.1 : ℂ)).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero, mul_one, one_mul]
    calc
      ‖1 - |p.1| / (2 * lam)‖ * (‖psiScaled p.2 - 1‖ * Real.exp (-ε * p.2))
          ≤ 1 * ((Real.log 4 + 5) * Real.exp (-ε * p.2)) := by
            gcongr
      _ = (Real.log 4 + 5) * Real.exp (-ε * p.2) := one_mul _
  have hLHS :
      ∫ t in Icc (-2 * lam) (2 * lam),
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H ((ε : ℂ) + Complex.I * t) *
          Complex.exp (Complex.I * x * t)) =
      ∫ t, (∫ u, F (t, u) ∂ν) ∂μ := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hre : 0 < ((ε : ℂ) + Complex.I * t).re := by simp [hε]
    rw [H_eq_laplace hre]
    change (((1 - |t| / (2 * lam) : ℝ) : ℂ) *
      (∫ u, (((psiScaled u - 1 : ℝ) : ℂ) * Complex.exp (-((ε : ℂ) + Complex.I * t) * u)) ∂ν) *
      Complex.exp (Complex.I * x * t)) = ∫ u, F (t, u) ∂ν
    rw [mul_assoc, mul_comm (∫ u, _ ∂ν), ← mul_assoc, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp [F]; ring
  rw [hLHS, MeasureTheory.integral_integral_swap hF_int]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hfactor : ∀ t : ℝ, F (t, u) =
      ((((psiScaled u - 1) * Real.exp (-ε * u) : ℝ) : ℂ)) *
        ((((1 - |t| / (2 * lam) : ℝ) : ℂ)) * Complex.exp (Complex.I * t * ((x - u : ℝ) : ℂ))) := by
    intro t
    dsimp [F]
    have hexp :
        Complex.exp (-((ε : ℂ) + Complex.I * t) * u) * Complex.exp (Complex.I * x * t) =
        (Real.exp (-ε * u) : ℂ) * Complex.exp (Complex.I * t * ((x - u : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul]
    calc
      ((1 - |t| / (2 * lam) : ℝ) : ℂ) *
          (((psiScaled u - 1 : ℝ) : ℂ) * Complex.exp (-((ε : ℂ) + Complex.I * t) * u)) *
          Complex.exp (Complex.I * x * t)
          = ((1 - |t| / (2 * lam) : ℝ) : ℂ) * ((psiScaled u - 1 : ℝ) : ℂ) *
              (Complex.exp (-((ε : ℂ) + Complex.I * t) * u) * Complex.exp (Complex.I * x * t)) := by
            ring
      _ = ((1 - |t| / (2 * lam) : ℝ) : ℂ) * ((psiScaled u - 1 : ℝ) : ℂ) *
            ((Real.exp (-ε * u) : ℂ) * Complex.exp (Complex.I * t * ((x - u : ℝ) : ℂ))) := by
            rw [hexp]
      _ = ((psiScaled u - 1 : ℝ) : ℂ) * (Real.exp (-ε * u) : ℂ) *
            (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * ((x - u : ℝ) : ℂ))) := by
            ring
  simp_rw [hfactor]
  rw [MeasureTheory.integral_const_mul]
  change ((((psiScaled u - 1) * Real.exp (-ε * u) : ℝ) : ℂ)) *
    (∫ t in Icc (-2 * lam) (2 * lam),
      (((1 - |t| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * t * ((x - u : ℝ) : ℂ)))) = _
  rw [fejer_integral hlam (x - u), ← Complex.ofReal_mul]

private lemma fejer_limit_eq {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ∫ t in Icc (-2 * lam) (2 * lam),
      (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) *
        Complex.exp (Complex.I * x * t)) =
    ∫ u in Ioi (0 : ℝ),
      ((((psiScaled u - 1) * (lam * K0 (lam * (x - u))) : ℝ) : ℂ)) := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n => by
    dsimp [eps]; rw [div_le_one (by positivity)]; linarith
  have heps_zero : Tendsto eps atTop (nhds 0) := by
    simpa [eps] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- Uniform bound for H on [0, 1] × [-2λ, 2λ]
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-2 * lam) (2 * lam)
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => H ((p.1 : ℂ) + Complex.I * p.2)) S := by
    refine continuousOn_H.comp ?_ ?_
    · exact ((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    · intro p hp
      simp [hp.1.1]
  obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn hH_cont
  -- Limit of LHS as n → ∞
  have hLHS_lim : Tendsto
      (fun n : ℕ => ∫ t in Icc (-2 * lam) (2 * lam),
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H ((eps n : ℂ) + Complex.I * t) *
          Complex.exp (Complex.I * x * t)))
      atTop
      (nhds (∫ t in Icc (-2 * lam) (2 * lam),
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) *
          Complex.exp (Complex.I * x * t)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => max M 0) ?_ ?_ ?_ ?_
    · intro n
      have hcont_n : ContinuousOn
          (fun t : ℝ => (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H ((eps n : ℂ) + Complex.I * t) *
            Complex.exp (Complex.I * x * t))) (Icc (-2 * lam) (2 * lam)) := by
        have h1 : ContinuousOn (fun t : ℝ => ((1 - |t| / (2 * lam) : ℝ) : ℂ)) (Icc (-2 * lam) (2 * lam)) :=
          (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const _))).continuousOn
        have h2 : ContinuousOn (fun t : ℝ => H ((eps n : ℂ) + Complex.I * t)) (Icc (-2 * lam) (2 * lam)) :=
          continuousOn_H.comp
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
            (fun t _ => by simp [(heps_pos n).le])
        have h3 : ContinuousOn (fun t : ℝ => Complex.exp (Complex.I * x * t)) (Icc (-2 * lam) (2 * lam)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        exact (h1.mul h2).mul h3
      exact hcont_n.aestronglyMeasurable measurableSet_Icc
    · exact integrableOn_const (by simp)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp]
      have hre : (Complex.I * (x : ℂ) * (t : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      have hw : ‖1 - |t| / (2 * lam)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · have : 0 ≤ |t| / (2 * lam) := div_nonneg (abs_nonneg _) (by linarith)
          linarith
        · rw [sub_nonneg, div_le_one (by linarith)]
          exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hHn : ‖H ((eps n : ℂ) + Complex.I * t)‖ ≤ max M 0 :=
        (hM (eps n, t) ⟨⟨(heps_pos n).le, heps_le n⟩, ht⟩).trans (le_max_left _ _)
      calc
        ‖1 - |t| / (2 * lam)‖ * ‖H ((eps n : ℂ) + Complex.I * t)‖
            ≤ 1 * max M 0 := by gcongr
        _ = max M 0 := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      have hzt : Tendsto (fun n : ℕ => (eps n : ℂ) + Complex.I * t) atTop (nhds (Complex.I * t)) := by
        have h1 : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (nhds 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp heps_zero
        simpa using h1.add tendsto_const_nhds
      have hHlim : Tendsto (fun n : ℕ => H ((eps n : ℂ) + Complex.I * t)) atTop
          (nhds (H (Complex.I * t))) :=
        ((analyticAt_H (by simp : (0 : ℝ) ≤ (Complex.I * (t : ℂ)).re)).continuousAt.tendsto).comp hzt
      exact (tendsto_const_nhds.mul hHlim).mul tendsto_const_nhds
  -- Limit of RHS as n → ∞
  have hRHS_lim : Tendsto
      (fun n : ℕ => ∫ u in Ioi (0 : ℝ),
        ((((psiScaled u - 1) * Real.exp (-eps n * u) * (lam * K0 (lam * (x - u))) : ℝ) : ℂ)))
      atTop
      (nhds (∫ u in Ioi (0 : ℝ),
        ((((psiScaled u - 1) * (lam * K0 (lam * (x - u))) : ℝ) : ℂ)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u => (Real.log 4 + 5) * (lam * K0 (lam * (x - u)))) ?_ ?_ ?_ ?_
    · intro n
      have hm : Measurable (fun u : ℝ =>
          ((((psiScaled u - 1) * Real.exp (-eps n * u) * (lam * K0 (lam * (x - u))) : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.measurable.comp
          (((measurable_psiScaled.sub measurable_const).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
            (measurable_const.mul (measurable_K0.comp (measurable_const.mul (measurable_const.sub measurable_id)))))
      exact hm.aestronglyMeasurable
    · exact ((K0_shift_scale_integrable hlam x).const_mul (Real.log 4 + 5)).integrableOn
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hpsi : |psiScaled u - 1| ≤ Real.log 4 + 5 := by
        rw [abs_le]
        have hnn := psiScaled_nonneg u
        have hle := psiScaled_le u
        have hlog_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        constructor <;> linarith
      have hexp : |Real.exp (-eps n * u)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have h1 : 0 ≤ eps n * u := mul_nonneg (heps_pos n).le hu.le
        linarith
      have hk_nn : 0 ≤ lam * K0 (lam * (x - u)) := mul_nonneg hlam.le (K0_nonneg _)
      have hk : |lam * K0 (lam * (x - u))| = lam * K0 (lam * (x - u)) := abs_of_nonneg hk_nn
      rw [hk]
      calc
        |psiScaled u - 1| * |Real.exp (-eps n * u)| * (lam * K0 (lam * (x - u)))
            ≤ (Real.log 4 + 5) * 1 * (lam * K0 (lam * (x - u))) := by
              gcongr
        _ = (Real.log 4 + 5) * (lam * K0 (lam * (x - u))) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp : Tendsto (fun n : ℕ => Real.exp (-eps n * u)) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ => -eps n * u) atTop (nhds 0) := by
          simpa using (heps_zero.neg.mul_const u)
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
      have hreal : Tendsto
          (fun n : ℕ => (psiScaled u - 1) * Real.exp (-eps n * u) * (lam * K0 (lam * (x - u))))
          atTop (nhds ((psiScaled u - 1) * (lam * K0 (lam * (x - u))))) := by
        simpa using ((tendsto_const_nhds.mul hexp).mul_const _)
      exact (Complex.continuous_ofReal.tendsto _).comp hreal
  have heq : (fun n : ℕ => ∫ t in Icc (-2 * lam) (2 * lam),
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H ((eps n : ℂ) + Complex.I * t) *
          Complex.exp (Complex.I * x * t))) =
      (fun n : ℕ => ∫ u in Ioi (0 : ℝ),
        ((((psiScaled u - 1) * Real.exp (-eps n * u) * (lam * K0 (lam * (x - u))) : ℝ) : ℂ))) :=
    funext fun n => fubini_fejer_eq hlam (heps_pos n) x
  rw [heq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

private lemma hasDerivAt_H_imag (t : ℝ) :
    HasDerivAt (fun s : ℝ => H (Complex.I * s)) (deriv H (Complex.I * t) * Complex.I) t := by
  have h1 : HasDerivAt H (deriv H (Complex.I * t)) (Complex.I * t) :=
    (analyticAt_H (by simp : (0 : ℝ) ≤ (Complex.I * (t : ℂ)).re)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I t := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul Complex.I
  exact (h1.comp (t : ℂ) h2).comp_ofReal

private lemma continuous_deriv_H_imag : Continuous (fun t : ℝ => deriv H (Complex.I * t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : ContinuousAt (deriv H) (Complex.I * t) :=
    (analyticAt_H (by simp : (0 : ℝ) ≤ (Complex.I * (t : ℂ)).re)).deriv.continuousAt
  have h2 : ContinuousAt (fun s : ℝ => Complex.I * (s : ℂ)) t :=
    (continuous_const.mul Complex.continuous_ofReal).continuousAt
  exact ContinuousAt.comp (f := fun s : ℝ => Complex.I * (s : ℂ)) h1 h2

private lemma fejer_LHS_tendsto_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (fun x : ℝ => ∫ t in Icc (-2 * lam) (2 * lam),
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) *
          Complex.exp (Complex.I * x * t)))
      atTop (nhds 0) := by
  let φ₁ : ℝ → ℂ := fun t => ((1 - t / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t)
  let φ₁' : ℝ → ℂ := fun t =>
    ((-(1 / (2 * lam)) : ℝ) : ℂ) * H (Complex.I * t) +
      ((1 - t / (2 * lam) : ℝ) : ℂ) * (deriv H (Complex.I * t) * Complex.I)
  let φ₂ : ℝ → ℂ := fun t => ((1 + t / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t)
  let φ₂' : ℝ → ℂ := fun t =>
    (((1 / (2 * lam)) : ℝ) : ℂ) * H (Complex.I * t) +
      ((1 + t / (2 * lam) : ℝ) : ℂ) * (deriv H (Complex.I * t) * Complex.I)
  have hφ₁ : ∀ t : ℝ, HasDerivAt φ₁ (φ₁' t) t := by
    intro t
    have hw : HasDerivAt (fun s : ℝ => ((1 - s / (2 * lam) : ℝ) : ℂ))
        ((-(1 / (2 * lam)) : ℝ) : ℂ) t := by
      have hreal : HasDerivAt (fun s : ℝ => 1 - s / (2 * lam)) (-(1 / (2 * lam))) t :=
        ((hasDerivAt_id t).div_const (2 * lam)).const_sub 1
      exact hreal.ofReal_comp
    exact hw.mul (hasDerivAt_H_imag t)
  have hφ₂ : ∀ t : ℝ, HasDerivAt φ₂ (φ₂' t) t := by
    intro t
    have hw : HasDerivAt (fun s : ℝ => ((1 + s / (2 * lam) : ℝ) : ℂ))
        (((1 / (2 * lam)) : ℝ) : ℂ) t := by
      have hreal : HasDerivAt (fun s : ℝ => 1 + s / (2 * lam)) (1 / (2 * lam)) t :=
        ((hasDerivAt_id t).div_const (2 * lam)).const_add 1
      exact hreal.ofReal_comp
    exact hw.mul (hasDerivAt_H_imag t)
  have hH_cont : Continuous (fun t : ℝ => H (Complex.I * t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun s : ℝ => Complex.I * (s : ℂ))
        (analyticAt_H (by simp : (0 : ℝ) ≤ (Complex.I * (t : ℂ)).re)).continuousAt
        (continuous_const.mul Complex.continuous_ofReal).continuousAt
  have hφ₁'_cont : Continuous φ₁' :=
    (continuous_const.mul hH_cont).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const _))).mul
        (continuous_deriv_H_imag.mul continuous_const))
  have hφ₂'_cont : Continuous φ₂' :=
    (continuous_const.mul hH_cont).add
      ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.div_const _))).mul
        (continuous_deriv_H_imag.mul continuous_const))
  let C : ℝ := (∫ t in (0 : ℝ)..(2 * lam), ‖φ₁' t‖) + (∫ t in (-2 * lam)..(0 : ℝ), ‖φ₂' t‖)
  have hbound : ∀ x : ℝ, 0 < x →
      ‖∫ t in Icc (-2 * lam) (2 * lam),
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) *
          Complex.exp (Complex.I * x * t))‖ ≤ C / x := by
    intro x hx
    have hix : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hx.ne')
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
    have hcont : Continuous (fun t : ℝ =>
        (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) * Complex.exp (Complex.I * x * t))) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const _))).mul hH_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-2 * lam) 0) (hcont.intervalIntegrable 0 (2 * lam))]
    have hsplit1 :
        ∫ t in (0 : ℝ)..(2 * lam),
          (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) * Complex.exp (Complex.I * x * t)) =
        ∫ t in (0 : ℝ)..(2 * lam), φ₁ t * Complex.exp (Complex.I * x * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * lam)] at ht
      simp [φ₁, abs_of_nonneg ht.1]
    have hsplit2 :
        ∫ t in (-2 * lam)..(0 : ℝ),
          (((1 - |t| / (2 * lam) : ℝ) : ℂ) * H (Complex.I * t) * Complex.exp (Complex.I * x * t)) =
        ∫ t in (-2 * lam)..(0 : ℝ), φ₂ t * Complex.exp (Complex.I * x * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith : -2 * lam ≤ 0)] at ht
      simp [φ₂, abs_of_nonpos ht.2, neg_div, sub_neg_eq_add]
    rw [hsplit1, hsplit2]
    let E : ℝ → ℂ := fun t => Complex.exp (Complex.I * x * t) / (Complex.I * x)
    have hE : ∀ t : ℝ, HasDerivAt E (Complex.exp (Complex.I * x * t)) t := by
      intro t
      have hlin : HasDerivAt (fun w : ℂ => Complex.I * (x : ℂ) * w) (Complex.I * x) t := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (x : ℂ))
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * x * s))
          (Complex.exp (Complex.I * x * t) * (Complex.I * x)) t :=
        ((Complex.hasDerivAt_exp _).comp (t : ℂ) hlin).comp_ofReal
      exact (hexp.div_const (Complex.I * x)).congr_deriv
        (by field_simp [Complex.I_ne_zero, ofReal_ne_zero.mpr hx.ne'])
    have hE_cont : Continuous (fun t : ℝ => Complex.exp (Complex.I * x * t)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => hφ₁ t) (fun t _ => hE t)
      (hφ₁'_cont.intervalIntegrable 0 (2 * lam)) (hE_cont.intervalIntegrable 0 (2 * lam))
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => hφ₂ t) (fun t _ => hE t)
      (hφ₂'_cont.intervalIntegrable (-2 * lam) 0) (hE_cont.intervalIntegrable (-2 * lam) 0)
    have hφ₁_end : φ₁ (2 * lam) = 0 := by
      dsimp only [φ₁]
      rw [div_self (by linarith : 2 * lam ≠ 0)]
      simp
    have hφ₂_end : φ₂ (-2 * lam) = 0 := by
      dsimp only [φ₂]
      rw [show -2 * lam / (2 * lam) = -1 by field_simp [hlam.ne']]
      simp
    have hφ_zero : φ₁ 0 = φ₂ 0 := by simp [φ₁, φ₂]
    rw [hibp1, hibp2, hφ₁_end, hφ₂_end, hφ_zero]
    have hcancel :
        (φ₂ 0 * E 0 - 0 * E (-2 * lam) - ∫ t in (-2 * lam)..0, φ₂' t * E t) +
        (0 * E (2 * lam) - φ₂ 0 * E 0 - ∫ t in 0..(2 * lam), φ₁' t * E t) =
        -(∫ t in (-2 * lam)..0, φ₂' t * E t) - (∫ t in 0..(2 * lam), φ₁' t * E t) := by ring
    rw [hcancel]
    have hE_norm : ∀ t : ℝ, ‖E t‖ = 1 / x := by
      intro t
      simp only [E, norm_div, Complex.norm_exp, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      have hre : (Complex.I * (x : ℂ) * (t : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    have hb1 : ‖∫ t in (0 : ℝ)..(2 * lam), φ₁' t * E t‖ ≤ (∫ t in (0 : ℝ)..(2 * lam), ‖φ₁' t‖) / x := by
      calc
        ‖∫ t in (0 : ℝ)..(2 * lam), φ₁' t * E t‖
            ≤ ∫ t in (0 : ℝ)..(2 * lam), ‖φ₁' t * E t‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ t in (0 : ℝ)..(2 * lam), ‖φ₁' t‖ * (1 / x) := by
              refine intervalIntegral.integral_congr fun t _ => ?_
              rw [norm_mul, hE_norm]
        _ = (∫ t in (0 : ℝ)..(2 * lam), ‖φ₁' t‖) / x := by
              rw [intervalIntegral.integral_mul_const, mul_one_div]
    have hb2 : ‖∫ t in (-2 * lam)..(0 : ℝ), φ₂' t * E t‖ ≤ (∫ t in (-2 * lam)..(0 : ℝ), ‖φ₂' t‖) / x := by
      calc
        ‖∫ t in (-2 * lam)..(0 : ℝ), φ₂' t * E t‖
            ≤ ∫ t in (-2 * lam)..(0 : ℝ), ‖φ₂' t * E t‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ t in (-2 * lam)..(0 : ℝ), ‖φ₂' t‖ * (1 / x) := by
              refine intervalIntegral.integral_congr fun t _ => ?_
              rw [norm_mul, hE_norm]
        _ = (∫ t in (-2 * lam)..(0 : ℝ), ‖φ₂' t‖) / x := by
              rw [intervalIntegral.integral_mul_const, mul_one_div]
    calc
      ‖-(∫ t in (-2 * lam)..0, φ₂' t * E t) - (∫ t in 0..(2 * lam), φ₁' t * E t)‖
          ≤ ‖-(∫ t in (-2 * lam)..0, φ₂' t * E t)‖ + ‖∫ t in 0..(2 * lam), φ₁' t * E t‖ :=
            norm_sub_le _ _
      _ = ‖∫ t in (-2 * lam)..0, φ₂' t * E t‖ + ‖∫ t in 0..(2 * lam), φ₁' t * E t‖ := by
            rw [norm_neg]
      _ ≤ (∫ t in (-2 * lam)..(0 : ℝ), ‖φ₂' t‖) / x + (∫ t in (0 : ℝ)..(2 * lam), ‖φ₁' t‖) / x :=
            add_le_add hb2 hb1
      _ = C / x := by dsimp [C]; ring
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact hbound x hx

private lemma integral_K_shift_eq {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ∫ u in Ioi (0 : ℝ), lam * K0 (lam * (x - u)) = ∫ v in Iio (lam * x), K0 v := by
  have h1 : ∫ u in Ioi (0 : ℝ), lam * K0 (lam * (x - u)) =
      ∫ w in Iio x, lam * K0 (lam * w) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Iio]
    rw [← MeasureTheory.integral_sub_left_eq_self (f := fun u : ℝ =>
      (Ioi (0 : ℝ)).indicator (fun u => lam * K0 (lam * (x - u))) u) volume x]
    congr 1; ext w
    simp only [Set.indicator, mem_Ioi, mem_Iio, sub_pos, sub_sub_cancel]
  rw [h1, ← MeasureTheory.integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_indicator measurableSet_Iio]
  have h2 : ∫ w : ℝ, (Iio x).indicator (fun w => lam * K0 (lam * w)) w =
      ∫ w : ℝ, lam * ((Iio (lam * x)).indicator K0 (lam * w)) := by
    congr 1; ext w
    by_cases hw : w < x
    · have hlw : lam * w < lam * x := mul_lt_mul_of_pos_left hw hlam
      simp [Set.indicator, hw, hlw]
    · have hlw : ¬ lam * w < lam * x := fun h => hw (lt_of_mul_lt_mul_left h hlam.le)
      simp [Set.indicator, hw, hlw]
  rw [h2, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (g := (Iio (lam * x)).indicator K0) lam]
  rw [abs_of_pos (inv_pos.mpr hlam), smul_eq_mul]
  field_simp [hlam.ne']

private lemma integral_K_shift_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ), lam * K0 (lam * (x - u))) atTop (nhds I0) := by
  simp_rw [integral_K_shift_eq hlam]
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun v => K0 v)
    (F := fun (x : ℝ) v => (Iio (lam * x)).indicator K0 v)
    (f := K0) (l := (atTop : Filter ℝ)) ?_ ?_ ?_ ?_
  · refine h.congr (fun x => ?_)
    exact MeasureTheory.integral_indicator measurableSet_Iio
  · exact Eventually.of_forall fun x => (measurable_K0.indicator measurableSet_Iio).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => K0_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ => K0_nonneg _) v
  · exact K0_integrable
  · exact Eventually.of_forall fun v => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (v / lam)] with x hx
      have hvx : v < lam * x := (div_lt_iff₀' hlam).mp hx
      simp [Set.indicator, hvx]

private lemma fejer_conv_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ), psiScaled u * (lam * K0 (lam * (x - u))))
      atTop (nhds I0) := by
  have hsub : Tendsto
      (fun x : ℝ => ∫ u in Ioi (0 : ℝ), (psiScaled u - 1) * (lam * K0 (lam * (x - u))))
      atTop (nhds 0) := by
    have hC := fejer_LHS_tendsto_zero hlam
    have hre := (Complex.continuous_re.tendsto 0).comp hC
    simp only [Complex.zero_re] at hre
    refine hre.congr fun x => ?_
    dsimp only [Function.comp_apply]
    rw [fejer_limit_eq hlam x, integral_complex_ofReal, Complex.ofReal_re]
  have hadd := hsub.add (integral_K_shift_tendsto hlam)
  rw [zero_add] at hadd
  refine hadd.congr fun x => ?_
  have hint1 : IntegrableOn (fun u : ℝ => (psiScaled u - 1) * (lam * K0 (lam * (x - u)))) (Ioi 0) := by
    have hm : Measurable (fun u : ℝ => (psiScaled u - 1) * (lam * K0 (lam * (x - u)))) :=
      (measurable_psiScaled.sub measurable_const).mul
        (measurable_const.mul (measurable_K0.comp (measurable_const.mul (measurable_const.sub measurable_id))))
    refine ((K0_shift_scale_integrable hlam x).const_mul (Real.log 4 + 5)).integrableOn.mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    have hk_nn : 0 ≤ lam * K0 (lam * (x - u)) := mul_nonneg hlam.le (K0_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
    have hpsi : |psiScaled u - 1| ≤ Real.log 4 + 5 := by
      rw [abs_le]
      have hnn := psiScaled_nonneg u
      have hle := psiScaled_le u
      have hlog_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> linarith
    gcongr
  have hint2 : IntegrableOn (fun u : ℝ => lam * K0 (lam * (x - u))) (Ioi 0) :=
    (K0_shift_scale_integrable hlam x).integrableOn
  rw [← MeasureTheory.integral_add hint1 hint2]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring

/-! ### Part 5: Monotonicity squeeze `psiScaled x → 1` → `θ(x)/x → 1` → `H2` -/

private lemma integral_K0_Icc_tendsto :
    Tendsto (fun R : ℝ => ∫ v in Icc (-R) R, K0 v) atTop (nhds I0) := by
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun v => K0 v)
    (F := fun (R : ℝ) v => (Icc (-R) R).indicator K0 v)
    (f := K0) (l := (atTop : Filter ℝ)) ?_ ?_ ?_ ?_
  · refine h.congr (fun R => MeasureTheory.integral_indicator measurableSet_Icc)
  · exact Eventually.of_forall fun R => (measurable_K0.indicator measurableSet_Icc).aestronglyMeasurable
  · exact Eventually.of_forall fun R => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => K0_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ => K0_nonneg _) v
  · exact K0_integrable
  · exact Eventually.of_forall fun v => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |v|] with R hR
      have hv : v ∈ Icc (-R) R := abs_le.mp hR
      simp [Set.indicator, hv]

private lemma psiScaled_mono_bound {x u : ℝ} (hxu : x ≤ u) :
    Real.exp (-(u - x)) * psiScaled x ≤ psiScaled u := by
  unfold psiScaled
  have hmono : Chebyshev.psi (Real.exp x) ≤ Chebyshev.psi (Real.exp u) :=
    Chebyshev.psi_mono (Real.exp_le_exp.mpr hxu)
  have hexp : Real.exp (-(u - x)) * Real.exp (-x) = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-(u - x)) * (Real.exp (-x) * Chebyshev.psi (Real.exp x))
        = Real.exp (-u) * Chebyshev.psi (Real.exp x) := by rw [← mul_assoc, hexp]
    _ ≤ Real.exp (-u) * Chebyshev.psi (Real.exp u) := by gcongr

private lemma psiScaled_tendsto_one : Tendsto psiScaled atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hI0 := I0_pos
  -- Choose del > 0 small enough that e^(2del) < 1 + η/2 and e^(-2del) > 1 - η/2
  have hdel_exists : ∃ del : ℝ, 0 < del ∧ Real.exp (2 * del) < 1 + η / 2 ∧
      1 - η / 2 < Real.exp (-2 * del) := by
    have h1 : Tendsto (fun del : ℝ => Real.exp (2 * del)) (𝓝 0) (𝓝 1) := by
      have hm : Tendsto (fun del : ℝ => (2 : ℝ) * del) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hm
    have h2 : Tendsto (fun del : ℝ => Real.exp (-2 * del)) (𝓝 0) (𝓝 1) := by
      have hm : Tendsto (fun del : ℝ => (-2 : ℝ) * del) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (-2 : ℝ)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hm
    have hev1 : ∀ᶠ del in 𝓝 (0 : ℝ), Real.exp (2 * del) < 1 + η / 2 :=
      h1.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ del in 𝓝 (0 : ℝ), 1 - η / 2 < Real.exp (-2 * del) :=
      h2.eventually (lt_mem_nhds (by linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
    refine ⟨r / 2, by linarith, ?_⟩
    have hmem : dist (r / 2) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    exact hball hmem
  obtain ⟨del, hdel, hexp_hi, hexp_lo⟩ := hdel_exists
  -- Choose λ > 0 large enough that ∫_{-λdel}^{λdel} K0 is very close to I0
  set C0 : ℝ := Real.log 4 + 4
  have hC0_pos : 0 < C0 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hgap_hi : 0 < (1 + η) * Real.exp (-2 * del) - 1 := by
    have hmul := mul_lt_mul_of_pos_right hexp_hi (Real.exp_pos (-2 * del))
    have h1 : Real.exp (2 * del) * Real.exp (-2 * del) = 1 := by rw [← Real.exp_add]; simp
    rw [h1] at hmul
    have hpos_e : 0 < Real.exp (-2 * del) := Real.exp_pos _
    nlinarith
  have hgap_lo : 0 < 1 - (1 - η) * Real.exp (2 * del) := by
    have hmul := mul_lt_mul_of_pos_right hexp_lo (Real.exp_pos (2 * del))
    have h1 : Real.exp (-2 * del) * Real.exp (2 * del) = 1 := by rw [← Real.exp_add]; simp
    rw [h1] at hmul
    have hpos_e : 0 < Real.exp (2 * del) := Real.exp_pos _
    nlinarith
  -- Pick ε_K > 0 small enough for both bounds
  let εK : ℝ := min (I0 * ((1 + η) * Real.exp (-2 * del) - 1) / (4 * (1 + η) * Real.exp (-2 * del) + 4))
    (I0 * (1 - (1 - η) * Real.exp (2 * del)) / (4 * C0 + 4))
  have hεK_pos : 0 < εK := by
    dsimp [εK]
    have hpos1 : 0 < 4 * (1 + η) * Real.exp (-2 * del) + 4 := by positivity
    have hpos2 : 0 < 4 * C0 + 4 := by linarith
    exact lt_min (div_pos (mul_pos hI0 hgap_hi) hpos1) (div_pos (mul_pos hI0 hgap_lo) hpos2)
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp integral_K0_Icc_tendsto) εK hεK_pos
  let lam : ℝ := (max R0 1) / del
  have hlam : 0 < lam := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hdel
  have hlamdel : R0 ≤ lam * del := by
    dsimp [lam]; rw [div_mul_cancel₀ _ hdel.ne']; exact le_max_left _ _
  have hK_close : |(∫ v in Icc (-(lam * del)) (lam * del), K0 v) - I0| < εK := by
    simpa [Real.dist_eq] using hR0 (lam * del) hlamdel
  have hK_ge : I0 - εK < ∫ v in Icc (-(lam * del)) (lam * del), K0 v := by
    linarith [(abs_lt.mp hK_close).1]
  have hK_tail : I0 - ∫ v in Icc (-(lam * del)) (lam * del), K0 v < εK := by linarith
  -- Use fejer_conv_tendsto at this fixed λ
  obtain ⟨X0, hX0⟩ := (Metric.tendsto_atTop.mp (fejer_conv_tendsto hlam)) εK hεK_pos
  refine ⟨max (X0 + del) (2 * del + 1), fun x hx => ?_⟩
  have hx1 : X0 + del ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 * del + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hconv_hi : ∫ u in Ioi (0 : ℝ), psiScaled u * (lam * K0 (lam * ((x + del) - u))) < I0 + εK := by
    have h := hX0 (x + del) (by linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hconv_lo : I0 - εK < ∫ u in Ioi (0 : ℝ), psiScaled u * (lam * K0 (lam * ((x - del) - u))) := by
    have h := hX0 (x - del) (by linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  -- Helper: integrability of psiScaled * K_lam
  have hint_conv : ∀ y : ℝ, IntegrableOn (fun u : ℝ => psiScaled u * (lam * K0 (lam * (y - u)))) (Ioi 0) := by
    intro y
    have hm : Measurable (fun u : ℝ => psiScaled u * (lam * K0 (lam * (y - u)))) :=
      measurable_psiScaled.mul
        (measurable_const.mul (measurable_K0.comp (measurable_const.mul (measurable_const.sub measurable_id))))
    refine ((K0_shift_scale_integrable hlam y).const_mul C0).integrableOn.mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    have hk_nn : 0 ≤ lam * K0 (lam * (y - u)) := mul_nonneg hlam.le (K0_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (psiScaled_nonneg u), abs_of_nonneg hk_nn]
    have hle := psiScaled_le u
    gcongr
  -- Change of variable on [a, b]
  have hcov_Icc : ∀ (y a b : ℝ), a ≤ b →
      ∫ u in Icc a b, lam * K0 (lam * (y - u)) = ∫ v in Icc (lam * (y - b)) (lam * (y - a)), K0 v := by
    intro y a b hab
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (by nlinarith : lam * (y - b) ≤ lam * (y - a))]
    have h1 := intervalIntegral.integral_comp_sub_left
      (f := fun w : ℝ => lam * K0 (lam * w)) y (a := a) (b := b)
    rw [h1]
    have h2 := intervalIntegral.integral_comp_mul_left
      (f := K0) (a := y - b) (b := y - a) hlam.ne'
    rw [intervalIntegral.integral_const_mul, h2, smul_eq_mul]
    field_simp [hlam.ne']
  -- 1. Upper bound: psiScaled x < 1 + η
  have h_upper : psiScaled x < 1 + η := by
    have hsub1 : Icc x (x + 2 * del) ⊆ Ioi (0 : ℝ) := fun u hu => by
      show 0 < u
      linarith [hu.1, hx_pos]
    have hle1 :
        ∫ u in Icc x (x + 2 * del), psiScaled u * (lam * K0 (lam * ((x + del) - u))) ≤
        ∫ u in Ioi (0 : ℝ), psiScaled u * (lam * K0 (lam * ((x + del) - u))) := by
      apply MeasureTheory.setIntegral_mono_set (hint_conv (x + del))
      · exact Eventually.of_forall fun u => mul_nonneg (psiScaled_nonneg u) (mul_nonneg hlam.le (K0_nonneg _))
      · exact Eventually.of_forall hsub1
    have hle2 :
        Real.exp (-2 * del) * psiScaled x * ∫ u in Icc x (x + 2 * del), lam * K0 (lam * ((x + del) - u)) ≤
        ∫ u in Icc x (x + 2 * del), psiScaled u * (lam * K0 (lam * ((x + del) - u))) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_mono_on
      · exact ((K0_shift_scale_integrable hlam (x + del)).const_mul _).integrableOn
      · exact (hint_conv (x + del)).mono_set hsub1
      · exact measurableSet_Icc
      · intro u hu
        have hmon := psiScaled_mono_bound hu.1
        have hexp_le : Real.exp (-2 * del) ≤ Real.exp (-(u - x)) :=
          Real.exp_le_exp.mpr (by linarith [hu.2])
        have hps_le : Real.exp (-2 * del) * psiScaled x ≤ psiScaled u :=
          (mul_le_mul_of_nonneg_right hexp_le (psiScaled_nonneg x)).trans hmon
        exact mul_le_mul_of_nonneg_right hps_le (mul_nonneg hlam.le (K0_nonneg _))
    have hcov := hcov_Icc (x + del) x (x + 2 * del) (by linarith)
    have hbounds : lam * (x + del - (x + 2 * del)) = -(lam * del) ∧ lam * (x + del - x) = lam * del := by
      constructor <;> ring
    rw [hbounds.1, hbounds.2] at hcov
    rw [hcov] at hle2
    have hcomb : Real.exp (-2 * del) * psiScaled x * (I0 - εK) ≤ I0 + εK := by
      have hnn : 0 ≤ Real.exp (-2 * del) * psiScaled x := mul_nonneg (Real.exp_nonneg _) (psiScaled_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hK_ge.le hnn
      linarith
    by_contra! hge
    have hbig : Real.exp (-2 * del) * (1 + η) * (I0 - εK) ≤ I0 + εK := by
      have hI_pos : 0 < I0 - εK := by
        have hle_eps : εK ≤ I0 / 4 := by
          have h1 : εK ≤ I0 * ((1 + η) * Real.exp (-2 * del) - 1) / (4 * (1 + η) * Real.exp (-2 * del) + 4) :=
            min_le_left _ _
          have hd1 : (1 + η) * Real.exp (-2 * del) - 1 ≤ (1 + η) * Real.exp (-2 * del) + 1 := by linarith
          have hd2 : 0 < 4 * (1 + η) * Real.exp (-2 * del) + 4 := by positivity
          calc
            εK ≤ I0 * ((1 + η) * Real.exp (-2 * del) - 1) / (4 * (1 + η) * Real.exp (-2 * del) + 4) := h1
            _ ≤ I0 * ((1 + η) * Real.exp (-2 * del) + 1) / (4 * (1 + η) * Real.exp (-2 * del) + 4) := by gcongr
            _ = I0 / 4 := by field_simp [hd2.ne']
        linarith
      have hmul : Real.exp (-2 * del) * (1 + η) * (I0 - εK) ≤
          Real.exp (-2 * del) * psiScaled x * (I0 - εK) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (Real.exp_nonneg _)) hI_pos.le
      exact hmul.trans hcomb
    have hε1 : εK * (4 * (1 + η) * Real.exp (-2 * del) + 4) ≤
        I0 * ((1 + η) * Real.exp (-2 * del) - 1) := by
      have h1 := min_le_left
        (I0 * ((1 + η) * Real.exp (-2 * del) - 1) / (4 * (1 + η) * Real.exp (-2 * del) + 4))
        (I0 * (1 - (1 - η) * Real.exp (2 * del)) / (4 * C0 + 4))
      have hd2 : 0 < 4 * (1 + η) * Real.exp (-2 * del) + 4 := by positivity
      exact (le_div_iff₀ hd2).mp h1
    have hpos_e : 0 < Real.exp (-2 * del) := Real.exp_pos _
    nlinarith
  -- 2. Lower bound: 1 - η < psiScaled x
  have h_lower : 1 - η < psiScaled x := by
    let A : Set ℝ := Icc (x - 2 * del) x
    have hA_sub : A ⊆ Ioi (0 : ℝ) := fun u hu => by
      show 0 < u
      linarith [hu.1, hx2]
    have hsplit :
        ∫ u in Ioi (0 : ℝ), psiScaled u * (lam * K0 (lam * ((x - del) - u))) =
        (∫ u in A, psiScaled u * (lam * K0 (lam * ((x - del) - u)))) +
        (∫ u in Ioi (0 : ℝ) \ A, psiScaled u * (lam * K0 (lam * ((x - del) - u)))) := by
      rw [← MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Ioi.diff measurableSet_Icc)
        ((hint_conv (x - del)).mono_set hA_sub)
        ((hint_conv (x - del)).mono_set sdiff_subset),
        Set.union_sdiff_cancel hA_sub]
    have hpart1 :
        ∫ u in A, psiScaled u * (lam * K0 (lam * ((x - del) - u))) ≤
        Real.exp (2 * del) * psiScaled x * I0 := by
      have h1 : ∫ u in A, psiScaled u * (lam * K0 (lam * ((x - del) - u))) ≤
          ∫ u in A, (Real.exp (2 * del) * psiScaled x) * (lam * K0 (lam * ((x - del) - u))) := by
        apply MeasureTheory.setIntegral_mono_on ((hint_conv (x - del)).mono_set hA_sub)
          (((K0_shift_scale_integrable hlam (x - del)).const_mul _).integrableOn) measurableSet_Icc
        intro u hu
        have hmon := psiScaled_mono_bound hu.2
        have hmul := mul_le_mul_of_nonneg_left hmon (Real.exp_nonneg (x - u))
        have hcancel : Real.exp (x - u) * Real.exp (-(x - u)) = 1 := by rw [← Real.exp_add]; simp
        rw [← mul_assoc, hcancel, one_mul] at hmul
        have hexp_le : Real.exp (x - u) ≤ Real.exp (2 * del) :=
          Real.exp_le_exp.mpr (by linarith [hu.1])
        have hps_le : psiScaled u ≤ Real.exp (2 * del) * psiScaled x :=
          hmul.trans (mul_le_mul_of_nonneg_right hexp_le (psiScaled_nonneg x))
        exact mul_le_mul_of_nonneg_right hps_le (mul_nonneg hlam.le (K0_nonneg _))
      rw [MeasureTheory.integral_const_mul] at h1
      have hcov := hcov_Icc (x - del) (x - 2 * del) x (by linarith)
      have hbounds : lam * (x - del - x) = -(lam * del) ∧ lam * (x - del - (x - 2 * del)) = lam * del := by
        constructor <;> ring
      rw [hbounds.1, hbounds.2] at hcov
      have hle_I0 : ∫ v in Icc (-(lam * del)) (lam * del), K0 v ≤ I0 :=
        MeasureTheory.setIntegral_le_integral K0_integrable (Eventually.of_forall K0_nonneg)
      have hnn : 0 ≤ Real.exp (2 * del) * psiScaled x := mul_nonneg (Real.exp_nonneg _) (psiScaled_nonneg _)
      exact h1.trans (by rw [hcov]; exact mul_le_mul_of_nonneg_left hle_I0 hnn)
    have hpart2 :
        ∫ u in Ioi (0 : ℝ) \ A, psiScaled u * (lam * K0 (lam * ((x - del) - u))) ≤
        C0 * εK := by
      have h1 : ∫ u in Ioi (0 : ℝ) \ A, psiScaled u * (lam * K0 (lam * ((x - del) - u))) ≤
          ∫ u in Ioi (0 : ℝ) \ A, C0 * (lam * K0 (lam * ((x - del) - u))) := by
        apply MeasureTheory.setIntegral_mono_on ((hint_conv (x - del)).mono_set sdiff_subset)
          (((K0_shift_scale_integrable hlam (x - del)).const_mul C0).integrableOn)
          (measurableSet_Ioi.diff measurableSet_Icc)
        intro u _
        exact mul_le_mul_of_nonneg_right (psiScaled_le u) (mul_nonneg hlam.le (K0_nonneg _))
      rw [MeasureTheory.integral_const_mul] at h1
      have htot : (∫ u in A, lam * K0 (lam * ((x - del) - u))) +
          (∫ u in Ioi (0 : ℝ) \ A, lam * K0 (lam * ((x - del) - u))) ≤ I0 := by
        rw [← MeasureTheory.setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Ioi.diff measurableSet_Icc)
          (K0_shift_scale_integrable hlam (x - del)).integrableOn
          (K0_shift_scale_integrable hlam (x - del)).integrableOn,
          Set.union_sdiff_cancel hA_sub, integral_K_shift_eq hlam]
        exact MeasureTheory.setIntegral_le_integral K0_integrable (Eventually.of_forall K0_nonneg)
      have hcov := hcov_Icc (x - del) (x - 2 * del) x (by linarith)
      have hbounds : lam * (x - del - x) = -(lam * del) ∧ lam * (x - del - (x - 2 * del)) = lam * del := by
        constructor <;> ring
      rw [hbounds.1, hbounds.2] at hcov
      dsimp only [A] at htot
      rw [hcov] at htot
      have hrem : ∫ u in Ioi (0 : ℝ) \ A, lam * K0 (lam * ((x - del) - u)) ≤ εK := by
        dsimp only [A]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hrem hC0_pos.le)
    have hcomb : I0 - εK < Real.exp (2 * del) * psiScaled x * I0 + C0 * εK := by linarith
    by_contra! hle
    have hsmall : Real.exp (2 * del) * psiScaled x * I0 ≤ Real.exp (2 * del) * (1 - η) * I0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)) hI0.le
    have hε2 : εK * (4 * C0 + 4) ≤ I0 * (1 - (1 - η) * Real.exp (2 * del)) := by
      have h1 := min_le_right
        (I0 * ((1 + η) * Real.exp (-2 * del) - 1) / (4 * (1 + η) * Real.exp (-2 * del) + 4))
        (I0 * (1 - (1 - η) * Real.exp (2 * del)) / (4 * C0 + 4))
      have hd2 : 0 < 4 * C0 + 4 := by linarith
      exact (le_div_iff₀ hd2).mp h1
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma psi_div_id_tendsto_one :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have h := psiScaled_tendsto_one.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, psiScaled, Real.exp_neg, Real.exp_log hx, inv_mul_eq_div]

private lemma theta_div_id_tendsto_one :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (nhds 0) := by
      have h1 : Tendsto Real.sqrt atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
          have hb : 0 ≤ max b 0 := le_max_right _ _
          calc b ≤ max b 0 := le_max_left _ _
            _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq hb).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩
      exact tendsto_const_nhds.div_atTop h1
    refine squeeze_zero' ?_ ?_ hsqrt
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      calc
        (Chebyshev.psi x - Chebyshev.theta x) / x
            ≤ (C * Real.sqrt x) / x := by gcongr; exact hC x
        _ = (C * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [hsq]
        _ = C / Real.sqrt x := by field_simp [hpos.ne']
  have hsub := psi_div_id_tendsto_one.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun x => by ring

private lemma exists_prime_in_interval {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hlt : Chebyshev.theta x < Chebyshev.theta ((1 + ε) * x)) :
    ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ (1 + ε) * x := by
  by_contra! hno
  have heq : Chebyshev.theta x = Chebyshev.theta ((1 + ε) * x) := by
    unfold Chebyshev.theta
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by nlinarith))⟩, hp.2⟩
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp hnot
      exfalso
      have hple : (p : ℝ) ≤ (1 + ε) * x := (Nat.le_floor_iff (by nlinarith)).mp hp.1.2
      have hpx : x < (p : ℝ) := by
        by_contra! hle
        exact hnot ⟨⟨hp.1.1, (Nat.le_floor_iff (by linarith)).mpr hle⟩, hp.2⟩
      exact (hno p hp.2 hpx).not_ge hple
  linarith

private lemma nth_prime_succ_le_of_prime_gt {K q : ℕ} (hq : q.Prime)
    (hgt : Nat.nth Nat.Prime K < q) : Nat.nth Nat.Prime (K + 1) ≤ q := by
  have hc1 : K + 1 ≤ Nat.count Nat.Prime q := by
    have hK : Nat.count Nat.Prime (Nat.nth Nat.Prime K + 1) = K + 1 := by
      rw [Nat.count_succ, if_pos (Nat.prime_nth_prime K),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    rw [← hK]
    exact Nat.count_monotone Nat.Prime (by omega)
  have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  rw [← hq_eq]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hc1

private theorem h2_proof : OMA.R_mo_313999_R1.H2 := by
  unfold OMA.R_mo_313999_R1.H2
  rw [Metric.tendsto_atTop]
  intro ε hε
  let del : ℝ := ε / 2
  have hdel : 0 < del := half_pos hε
  let c : ℝ := del / (3 + del)
  have hc_pos : 0 < c := div_pos hdel (by linarith)
  obtain ⟨X0, hX0⟩ := (Metric.tendsto_atTop.mp theta_div_id_tendsto_one) c hc_pos
  have hnth_atTop : Tendsto (fun K : ℕ => (Nat.nth Nat.Prime K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp OMA.R_mo_313999_R1.tendsto_nth_prime
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hnth_atTop.eventually (eventually_ge_atTop (max X0 1)))
  refine ⟨K0, fun K hK => ?_⟩
  set pK : ℝ := (Nat.nth Nat.Prime K : ℝ)
  set pK1 : ℝ := (Nat.nth Nat.Prime (K + 1) : ℝ)
  have hpK_ge : max X0 1 ≤ pK := hK0 K hK
  have hpK_X0 : X0 ≤ pK := le_trans (le_max_left _ _) hpK_ge
  have hpK_one : 1 ≤ pK := le_trans (le_max_right _ _) hpK_ge
  have hpK_pos : 0 < pK := by linarith
  have h1 := hX0 pK hpK_X0
  have h2 := hX0 ((1 + del) * pK) (by nlinarith)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hθ_hi : Chebyshev.theta pK < (1 + c) * pK := by
    have : Chebyshev.theta pK / pK < 1 + c := by linarith [h1.2]
    rwa [div_lt_iff₀ hpK_pos] at this
  have hθ_lo : (1 - c) * ((1 + del) * pK) < Chebyshev.theta ((1 + del) * pK) := by
    have : 1 - c < Chebyshev.theta ((1 + del) * pK) / ((1 + del) * pK) := by linarith [h2.1]
    rwa [lt_div_iff₀ (by nlinarith)] at this
  have hgap : (1 + c) * pK < (1 - c) * ((1 + del) * pK) := by
    have hcoeff : 1 + c < (1 - c) * (1 + del) := by
      have hdiff : (1 - c) * (1 + del) - (1 + c) = del / (3 + del) := by
        dsimp [c]; field_simp [show (3 : ℝ) + del ≠ 0 by linarith]; ring
      linarith [div_pos hdel (show (0 : ℝ) < 3 + del by linarith)]
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hcoeff hpK_pos
  obtain ⟨q, hq, hq_gt, hq_le⟩ := exists_prime_in_interval hpK_one hdel (hθ_hi.trans (hgap.trans hθ_lo))
  have hq_nat : Nat.nth Nat.Prime K < q := Nat.cast_lt.mp hq_gt
  have hpK1_le_q : pK1 ≤ (q : ℝ) := Nat.cast_le.mpr (nth_prime_succ_le_of_prime_gt hq hq_nat)
  have hpK_lt_pK1 : pK < pK1 :=
    Nat.cast_lt.mpr (OMA.R_mo_313999_R1.nth_prime_strictMono (Nat.lt_succ_self K))
  have hfrac_nn : 0 ≤ (pK1 - pK) / pK := div_nonneg (by linarith) hpK_pos.le
  have hfrac_le : (pK1 - pK) / pK ≤ del := by
    rw [div_le_iff₀ hpK_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfrac_nn]
  dsimp only [del] at hfrac_le
  linarith

end OMA.P_mo_313999_R1_H2

theorem OMA.solution : OMA.R_mo_313999_R1.H2 :=
  OMA.P_mo_313999_R1_H2.h2_proof
