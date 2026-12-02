import OMAReductions.R_oeis_a390642_R1

-- Step oeis-a390642.R1.H2: hypothesis H2 of reduction oeis-a390642.R1
-- Credit: @Yukinoa111

open Filter MeasureTheory Set Real
open scoped Topology BigOperators ENNReal

namespace OMA.P_oeis_a390642_R1_H2

private def pairsFn (w : ℕ → ℕ) (m x : ℕ) : ℕ :=
  ((Finset.range m ×ˢ Finset.range m).filter
    (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ w ij.1 + w ij.2 ≤ x)).card

private def countA (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => v j ≤ k)).card

private def countP (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k ×ˢ Finset.range k).filter
    (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ v ij.1 + v ij.2 ≤ k)).card

private def countR (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k ×ˢ Finset.range k).filter
    (fun ij : ℕ × ℕ => v ij.1 + v ij.2 ≤ k)).card

private theorem strictMono_ge_succ {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (j : ℕ) :
    j + 1 ≤ v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt := hv (show j < j + 1 by omega)
    omega

private theorem le_iff_lt_countA {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (k j : ℕ) :
    v j ≤ k ↔ j < countA v k := by
  have hge : ∀ i, i + 1 ≤ v i := strictMono_ge_succ hv h0
  constructor
  · intro hjk
    have hsub : Finset.range (j + 1) ⊆ (Finset.range k).filter (fun i => v i ≤ k) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hvi : v i ≤ k := (hv.monotone hij).trans hjk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (by have := hge i; omega) hvi), hvi⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact Nat.lt_of_succ_le hcard
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.range k).filter (fun i => v i ≤ k) ⊆ Finset.range j := by
      intro i hi
      have hvi : v i ≤ k := (Finset.mem_filter.mp hi).2
      have hij : i < j := hv.lt_iff_lt.mp (lt_of_le_of_lt hvi hnot)
      exact Finset.mem_range.mpr hij
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact not_lt_of_ge hcard hlt

private theorem countA_apply {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (n : ℕ) :
    countA v (v n) = n + 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hle := (le_iff_lt_countA hv h0 (v n) (n + 1)).mpr hgt
    have := hv (show n < n + 1 by omega)
    omega
  · have hlt := (le_iff_lt_countA hv h0 (v n) n).mp le_rfl
    omega

private theorem countA_mono {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) :
    Monotone (countA v) := by
  intro a b hab
  have hge := strictMono_ge_succ hv h0
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, hvi⟩ := Finset.mem_filter.mp hi
  have hvb : v i ≤ b := hvi.trans hab
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hge i; omega), hvb⟩

private theorem countR_mono {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) :
    Monotone (countR v) := by
  intro a b hab
  have hge := strictMono_ge_succ hv h0
  apply Finset.card_le_card
  intro ij hij
  obtain ⟨_, hsum⟩ := Finset.mem_filter.mp hij
  have hsb : v ij.1 + v ij.2 ≤ b := hsum.trans hab
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsb⟩
  · exact Finset.mem_range.mpr (by have := hge ij.1; omega)
  · exact Finset.mem_range.mpr (by have := hge ij.2; omega)

private theorem pairsFn_eq_countP {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (n : ℕ) :
    pairsFn v n (v n) = countP v (v n) := by
  have hge := strictMono_ge_succ hv h0
  unfold pairsFn countP
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, _⟩, hij, hsum⟩
    exact ⟨⟨by have := hge i; omega, by have := hge j; omega⟩, hij, hsum⟩
  · rintro ⟨⟨_, _⟩, hij, hsum⟩
    have hi : v i < v n := by have := hge j; omega
    have hj : v j < v n := by have := hge i; omega
    exact ⟨⟨hv.lt_iff_lt.mp hi, hv.lt_iff_lt.mp hj⟩, hij, hsum⟩

private theorem countR_add_diag {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (k : ℕ) :
    countR v k + countA v (k / 2) = 2 * countP v k := by
  have hge := strictMono_ge_succ hv h0
  let S := (Finset.range k ×ˢ Finset.range k).filter (fun ij : ℕ × ℕ => v ij.1 + v ij.2 ≤ k)
  let Slt := S.filter (fun ij => ij.1 < ij.2)
  let Seq := S.filter (fun ij => ij.1 = ij.2)
  let Sgt := S.filter (fun ij => ij.2 < ij.1)
  have hP : countP v k = Slt.card + Seq.card := by
    have hdisj : Disjoint Slt Seq := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : Slt ∪ Seq = (Finset.range k ×ˢ Finset.range k).filter
        (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ v ij.1 + v ij.2 ≤ k) := by
      ext ⟨i, j⟩
      simp only [Slt, Seq, S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> exact ⟨h1, by omega, h2⟩
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_eq_of_le h2 with hlt | heq
        · exact Or.inl ⟨⟨h1, h3⟩, hlt⟩
        · exact Or.inr ⟨⟨h1, h3⟩, heq⟩
    rw [countP, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hswap : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      simp only [Sgt, Slt, S, Finset.mem_filter, Finset.mem_product] at hij ⊢
      exact ⟨⟨⟨hij.1.1.2, hij.1.1.1⟩, by omega⟩, hij.2⟩
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨i, j⟩ hij
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Sgt, Slt, S, Finset.mem_filter, Finset.mem_product] at hij ⊢
      exact ⟨⟨⟨hij.1.1.2, hij.1.1.1⟩, by omega⟩, hij.2⟩
  have hR : countR v k = (Slt ∪ Seq).card + Sgt.card := by
    have hdisj : Disjoint (Slt ∪ Seq) Sgt := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hlt | heq
      · have := (Finset.mem_filter.mp hlt).2; omega
      · have := (Finset.mem_filter.mp heq).2; omega
    have hunion : (Slt ∪ Seq) ∪ Sgt = S := by
      ext ⟨i, j⟩
      simp only [Slt, Seq, Sgt, S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨h, hlt⟩)
        · exact Or.inl (Or.inr ⟨h, heq⟩)
        · exact Or.inr ⟨h, hgt⟩
    rw [countR, show ((Finset.range k ×ˢ Finset.range k).filter
        (fun ij : ℕ × ℕ => v ij.1 + v ij.2 ≤ k)) = S from rfl,
      ← hunion, Finset.card_union_of_disjoint hdisj]
  have hdiag : Seq.card = countA v (k / 2) := by
    unfold countA
    refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      simp only [Seq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      have heq : i = j := hij.2
      subst heq
      have hvi : v i ≤ k / 2 := by omega
      exact ⟨by have := hge i; omega, hvi⟩
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 h
      have e1 : i1 = j1 := (Finset.mem_filter.mp h1).2
      have e2 : i2 = j2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext h (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨(i, i), ?_, rfl⟩
      simp only [Seq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, trivial⟩
  have hdisj2 : Disjoint Slt Seq := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [Finset.card_union_of_disjoint hdisj2] at hR
  omega

private theorem countA_half_sq_le_countR {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (k : ℕ) :
    (countA v (k / 2)) ^ 2 ≤ countR v k := by
  have hge := strictMono_ge_succ hv h0
  let m := countA v (k / 2)
  have hsub : Finset.range m ×ˢ Finset.range m ⊆
      (Finset.range k ×ˢ Finset.range k).filter (fun ij : ℕ × ℕ => v ij.1 + v ij.2 ≤ k) := by
    intro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hvi : v i ≤ k / 2 := (le_iff_lt_countA hv h0 (k / 2) i).mpr (Finset.mem_range.mp hi)
    have hvj : v j ≤ k / 2 := (le_iff_lt_countA hv h0 (k / 2) j).mpr (Finset.mem_range.mp hj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by dsimp only; omega⟩
    · exact Finset.mem_range.mpr (by have := hge i; omega)
    · exact Finset.mem_range.mpr (by have := hge j; omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, ← sq] at hcard
  exact hcard

private theorem countR_eq_zero_of_lt_two {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    {k : ℕ} (hk : k < 2) : countR v k = 0 := by
  have hge := strictMono_ge_succ hv h0
  unfold countR
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨i, j⟩ _
  dsimp only
  have := hge i; have := hge j; omega

private theorem countA_zero (v : ℕ → ℕ) : countA v 0 = 0 := by
  simp [countA]

private theorem countR_zero (v : ℕ → ℕ) : countR v 0 = 0 := by
  simp [countR]

private theorem realA_indicator_sum {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (x : ℝ) :
    ENNReal.ofReal (countA v ⌊x⌋₊ : ℝ) =
      ∑' k : ℕ, (Set.Ici (v k : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
  have hge := strictMono_ge_succ hv h0
  have hfin : (Finset.range ⌊x⌋₊).filter (fun k => v k ≤ ⌊x⌋₊) =
      (Finset.range (⌊x⌋₊ + 1)).filter (fun k => (v k : ℝ) ≤ x) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hvk⟩
      have hx0 : 0 ≤ x := by
        by_contra hneg
        push Not at hneg
        rw [Nat.floor_of_nonpos hneg.le] at hk
        omega
      exact ⟨by omega, (Nat.le_floor_iff hx0).mp hvk⟩
    · rintro ⟨_, hvk⟩
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hvk
      have hvk' : v k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hvk
      exact ⟨by have := hge k; omega, hvk'⟩
  have hsupp : ∀ k, k ∉ Finset.range (⌊x⌋₊ + 1) →
      (Set.Ici (v k : ℝ)).indicator (fun _ => (1 : ENNReal)) x = 0 := by
    intro k hk
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_Ici, not_le]
    have hk' : ⌊x⌋₊ + 1 ≤ k := by simpa [Finset.mem_range] using hk
    have hlt : x < (⌊x⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one x
    have hvge : (⌊x⌋₊ + 1 : ℝ) ≤ (v k : ℝ) := by exact_mod_cast (by have := hge k; omega : ⌊x⌋₊ + 1 ≤ v k)
    exact lt_of_lt_of_le hlt hvge
  rw [tsum_eq_sum hsupp]
  rw [countA, hfin, ENNReal.ofReal_natCast, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (v k : ℝ) ≤ x
  · simp [h]
  · simp [h]

private theorem realR_indicator_sum {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0) (x : ℝ) :
    ENNReal.ofReal (countR v ⌊x⌋₊ : ℝ) =
      ∑' p : ℕ × ℕ, (Set.Ici ((v p.1 + v p.2 : ℕ) : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
  have hge := strictMono_ge_succ hv h0
  let B := Finset.range (⌊x⌋₊ + 1) ×ˢ Finset.range (⌊x⌋₊ + 1)
  have hfin : (Finset.range ⌊x⌋₊ ×ˢ Finset.range ⌊x⌋₊).filter (fun p : ℕ × ℕ => v p.1 + v p.2 ≤ ⌊x⌋₊) =
      B.filter (fun p : ℕ × ℕ => ((v p.1 + v p.2 : ℕ) : ℝ) ≤ x) := by
    ext ⟨i, j⟩
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi, hj⟩, hsum⟩
      have hx0 : 0 ≤ x := by
        by_contra hneg
        push Not at hneg
        rw [Nat.floor_of_nonpos hneg.le] at hi
        omega
      exact ⟨⟨by omega, by omega⟩, (Nat.le_floor_iff hx0).mp hsum⟩
    · rintro ⟨_, hsum⟩
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hsum
      have hsum' : v i + v j ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hsum
      exact ⟨⟨by have := hge i; omega, by have := hge j; omega⟩, hsum'⟩
  have hsupp : ∀ p : ℕ × ℕ, p ∉ B →
      (Set.Ici ((v p.1 + v p.2 : ℕ) : ℝ)).indicator (fun _ => (1 : ENNReal)) x = 0 := by
    intro ⟨i, j⟩ hp
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_Ici, not_le]
    simp only [B, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    have hlt : x < (⌊x⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one x
    have hvge : ⌊x⌋₊ + 1 ≤ v i + v j := by
      rcases hp with hi | hj
      · have := hge i; omega
      · have := hge j; omega
    exact lt_of_lt_of_le hlt (by exact_mod_cast hvge)
  rw [tsum_eq_sum hsupp]
  rw [countR, hfin, ENNReal.ofReal_natCast, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ((v p.1 + v p.2 : ℕ) : ℝ) ≤ x
  · push_cast at h; simp [h]
  · push_cast at h; simp [h]

private theorem integral_exp_Ioi (t c : ℝ) (ht : 0 < t) :
    ∫ x in Ioi c, t * Real.exp (-t * x) = Real.exp (-t * c) := by
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun x => -Real.exp (-t * x)) (t * Real.exp (-t * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => -t * x) (-t) x := by
      simpa using (hasDerivAt_id x).const_mul (-t)
    have h2 : HasDerivAt (fun x => -Real.exp (-t * x)) (-(Real.exp (-t * x) * (-t))) x := h1.exp.neg
    exact h2.congr_deriv (by ring)
  have htend : Tendsto (fun x => -Real.exp (-t * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -t * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.exp (-t * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.neg
  have hint : IntegrableOn (fun x => t * Real.exp (-t * x)) (Ioi c) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hval

private theorem lintegral_exp_indicator {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (t * Real.exp (-t * x)) * (Ici c).indicator (fun _ => (1 : ENNReal)) x =
      ENNReal.ofReal (Real.exp (-t * c)) := by
  have hsub : Ioi (0 : ℝ) ∩ Ici c = Ici c := Set.inter_eq_right.mpr (fun x hx => lt_of_lt_of_le hc hx)
  have h1 : ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (t * Real.exp (-t * x)) * (Ici c).indicator (fun _ => (1 : ENNReal)) x =
      ∫⁻ x in Ici c, ENNReal.ofReal (t * Real.exp (-t * x)) := by
    calc
      _ = ∫⁻ x in Ioi (0 : ℝ), (Ici c).indicator (fun x => ENNReal.ofReal (t * Real.exp (-t * x))) x := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Ici c <;> simp [hx]
      _ = ∫⁻ x in (Ioi (0 : ℝ) ∩ Ici c), ENNReal.ofReal (t * Real.exp (-t * x)) := by
        rw [setLIntegral_indicator measurableSet_Ici, Set.inter_comm]
      _ = ∫⁻ x in Ici c, ENNReal.ofReal (t * Real.exp (-t * x)) := by rw [hsub]
  rw [h1, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun x => -Real.exp (-t * x)) (t * Real.exp (-t * x)) x := by
    intro x _
    have h1' : HasDerivAt (fun x => -t * x) (-t) x := by simpa using (hasDerivAt_id x).const_mul (-t)
    have h2' : HasDerivAt (fun x => -Real.exp (-t * x)) (-(Real.exp (-t * x) * (-t))) x := h1'.exp.neg
    exact h2'.congr_deriv (by ring)
  have htend : Tendsto (fun x => -Real.exp (-t * x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id)).neg
  have hint : IntegrableOn (fun x => t * Real.exp (-t * x)) (Ioi c) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)]
  rw [integral_exp_Ioi t c ht]

private theorem summable_exp_seq {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    {t : ℝ} (ht : 0 < t) : Summable (fun k : ℕ => Real.exp (-t * (v k : ℝ))) := by
  have hge := strictMono_ge_succ hv h0
  have hgeom : Summable (fun k : ℕ => (Real.exp (-t)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (v k : ℝ) := by exact_mod_cast (by have := hge k; omega : k ≤ v k)
  nlinarith

private theorem laplace_A {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => t * Real.exp (-t * x) * (countA v ⌊x⌋₊ : ℝ)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), t * Real.exp (-t * x) * (countA v ⌊x⌋₊ : ℝ) =
      ∑' k : ℕ, Real.exp (-t * (v k : ℝ)) := by
  have hge := strictMono_ge_succ hv h0
  have hsum := summable_exp_seq hv h0 ht
  have hmeasA : Measurable (fun x : ℝ => (countA v ⌊x⌋₊ : ℝ)) :=
    ((countA_mono hv h0).comp Nat.floor_mono |> Monotone.comp Nat.mono_cast).measurable
  have hmeas : Measurable (fun x : ℝ => t * Real.exp (-t * x) * (countA v ⌊x⌋₊ : ℝ)) := by
    exact (measurable_const.mul ((measurable_const.mul measurable_id).exp)).mul hmeasA
  have hlint : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t * x) * (countA v ⌊x⌋₊ : ℝ)) =
      ENNReal.ofReal (∑' k : ℕ, Real.exp (-t * (v k : ℝ))) := by
    calc
      _ = ∫⁻ x in Ioi (0 : ℝ), ∑' k : ℕ,
          ENNReal.ofReal (t * Real.exp (-t * x)) *
            (Ici (v k : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_mul (by positivity), realA_indicator_sum hv h0 x, ← ENNReal.tsum_mul_left]
      _ = ∑' k : ℕ, ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (t * Real.exp (-t * x)) *
            (Ici (v k : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
        apply lintegral_tsum
        intro k
        exact ((measurable_const.mul ((measurable_const.mul measurable_id).exp)).ennreal_ofReal.mul
          (measurable_const.indicator measurableSet_Ici)).aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * (v k : ℝ))) := by
        congr 1; ext k
        have hpos : (0 : ℝ) < (v k : ℝ) := by exact_mod_cast (by have := hge k; omega : 0 < v k)
        exact lintegral_exp_indicator ht hpos
      _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (-t * (v k : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hsum).symm
  have hint : IntegrableOn (fun x : ℝ => t * Real.exp (-t * x) * (countA v ⌊x⌋₊ : ℝ)) (Ioi 0) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)
  rw [hlint] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => by positivity)
    (tsum_nonneg fun _ => Real.exp_nonneg _)).mp heq

private theorem laplace_R {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => t * Real.exp (-t * x) * (countR v ⌊x⌋₊ : ℝ)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), t * Real.exp (-t * x) * (countR v ⌊x⌋₊ : ℝ) =
      (∑' k : ℕ, Real.exp (-t * (v k : ℝ))) ^ 2 := by
  have hge := strictMono_ge_succ hv h0
  have hsum := summable_exp_seq hv h0 ht
  have hprod : Summable (fun p : ℕ × ℕ => Real.exp (-t * ((v p.1 + v p.2 : ℕ) : ℝ))) := by
    have hmul : Summable (fun p : ℕ × ℕ => Real.exp (-t * (v p.1 : ℝ)) * Real.exp (-t * (v p.2 : ℝ))) :=
      hsum.mul_of_nonneg hsum (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    refine hmul.congr fun p => ?_
    rw [← Real.exp_add]
    congr 1; push_cast; ring
  have hprod_eq : (∑' p : ℕ × ℕ, Real.exp (-t * ((v p.1 + v p.2 : ℕ) : ℝ))) =
      (∑' k : ℕ, Real.exp (-t * (v k : ℝ))) ^ 2 := by
    rw [sq, hsum.tsum_mul_tsum hsum (hsum.mul_of_nonneg hsum (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _))]
    congr 1; ext p
    rw [← Real.exp_add]
    congr 1; push_cast; ring
  have hmeasR : Measurable (fun x : ℝ => (countR v ⌊x⌋₊ : ℝ)) :=
    ((countR_mono hv h0).comp Nat.floor_mono |> Monotone.comp Nat.mono_cast).measurable
  have hmeas : Measurable (fun x : ℝ => t * Real.exp (-t * x) * (countR v ⌊x⌋₊ : ℝ)) :=
    (measurable_const.mul ((measurable_const.mul measurable_id).exp)).mul hmeasR
  have hlint : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t * x) * (countR v ⌊x⌋₊ : ℝ)) =
      ENNReal.ofReal ((∑' k : ℕ, Real.exp (-t * (v k : ℝ))) ^ 2) := by
    calc
      _ = ∫⁻ x in Ioi (0 : ℝ), ∑' p : ℕ × ℕ,
          ENNReal.ofReal (t * Real.exp (-t * x)) *
            (Ici ((v p.1 + v p.2 : ℕ) : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_mul (by positivity), realR_indicator_sum hv h0 x, ← ENNReal.tsum_mul_left]
      _ = ∑' p : ℕ × ℕ, ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (t * Real.exp (-t * x)) *
            (Ici ((v p.1 + v p.2 : ℕ) : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
        apply lintegral_tsum
        intro p
        exact ((measurable_const.mul ((measurable_const.mul measurable_id).exp)).ennreal_ofReal.mul
          (measurable_const.indicator measurableSet_Ici)).aemeasurable
      _ = ∑' p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-t * ((v p.1 + v p.2 : ℕ) : ℝ))) := by
        congr 1; ext p
        have hpos : (0 : ℝ) < ((v p.1 + v p.2 : ℕ) : ℝ) := by
          exact_mod_cast (by have := hge p.1; have := hge p.2; omega : 0 < v p.1 + v p.2)
        exact lintegral_exp_indicator ht hpos
      _ = ENNReal.ofReal (∑' p : ℕ × ℕ, Real.exp (-t * ((v p.1 + v p.2 : ℕ) : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hprod).symm
      _ = ENNReal.ofReal ((∑' k : ℕ, Real.exp (-t * (v k : ℝ))) ^ 2) := by rw [hprod_eq]
  have hint : IntegrableOn (fun x : ℝ => t * Real.exp (-t * x) * (countR v ⌊x⌋₊ : ℝ)) (Ioi 0) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)
  rw [hlint] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => by positivity)
    (sq_nonneg _)).mp heq

private theorem integral_Ioi_y_exp_neg :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-y) = 1 := by
  have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
  rw [Real.Gamma_two] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

private theorem integrableOn_Ioi_y_exp_neg :
    IntegrableOn (fun y : ℝ => y * Real.exp (-y)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

private theorem integral_Ioi_exp_neg_mul_sqrt :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y) * Real.sqrt y = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_eq_integral (s := (3 : ℝ) / 2) (by norm_num)
  have hg : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hg] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private theorem integrableOn_Ioi_exp_neg_mul_sqrt :
    IntegrableOn (fun y : ℝ => Real.exp (-y) * Real.sqrt y) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (3 : ℝ) / 2) (by norm_num)
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private theorem integral_comp_scale_Ioi {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), F (y / a) = a * ∫ x in Ioi (0 : ℝ), F x := by
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi' (fun y => F (y / a)) (0 : ℝ) ha
  simp only [mul_zero, smul_eq_mul] at h1
  have h2 : (fun x => F (a * x / a)) = F := by
    ext x
    rw [mul_div_cancel_left₀ x ha.ne']
  rw [h2] at h1
  exact h1.symm

private theorem integral_exp_neg_mul_Ioi_sqrt {m : ℕ} (hm : 0 < m) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * y)) * Real.sqrt y =
      Real.sqrt Real.pi / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub := integral_comp_scale_Ioi hm0 (fun x => Real.exp (-((m : ℝ) * x)) * Real.sqrt x)
  have hlhs : ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * (y / (m : ℝ)))) * Real.sqrt (y / (m : ℝ)) =
      (1 / Real.sqrt (m : ℝ)) * (Real.sqrt Real.pi / 2) := by
    rw [← integral_Ioi_exp_neg_mul_sqrt, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [mul_div_cancel₀ y hm0.ne', Real.sqrt_div (le_of_lt hy)]
    ring
  rw [hlhs] at hsub
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  have hms_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have : ∫ x in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * x)) * Real.sqrt x =
      ((1 / Real.sqrt (m : ℝ)) * (Real.sqrt Real.pi / 2)) / (m : ℝ) := by
    rw [hsub, mul_div_cancel_left₀ _ hm_ne]
  rw [this]
  field_simp

private theorem integrableOn_exp_neg_mul_sqrt {m : ℕ} (hm : 0 < m) :
    IntegrableOn (fun y : ℝ => Real.exp (-((m : ℝ) * y)) * Real.sqrt y) (Ioi 0) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine integrableOn_Ioi_exp_neg_mul_sqrt.mono' ?_ ?_
  · exact ((((measurable_const.mul measurable_id).neg).exp).mul measurable_id.sqrt).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : Real.exp (-((m : ℝ) * y)) ≤ Real.exp (-y) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg y)

private theorem tendsto_countR_div_self {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    (hgap : Tendsto (fun n : ℕ => (v (n + 1) : ℝ) / (v n : ℝ)) atTop (𝓝 1))
    (hpairs : Tendsto (fun n : ℕ => ((pairsFn v n (v n) + (n + 1) : ℕ) : ℝ) / (v n : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (countR v ⌊x⌋₊ : ℝ) / x) atTop (𝓝 2) := by
  have hge := strictMono_ge_succ hv h0
  have hv_pos (n : ℕ) : (0 : ℝ) < (v n : ℝ) := by exact_mod_cast (by have := hge n; omega : 0 < v n)
  have h1 : ∀ᶠ n : ℕ in atTop, countP v (v n) + (n + 1) ≤ 2 * v n := by
    have hlt := hpairs.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [hlt] with n hn
    rw [pairsFn_eq_countP hv h0 n, div_lt_iff₀ (hv_pos n)] at hn
    have hcast : ((countP v (v n) + (n + 1) : ℕ) : ℝ) ≤ ((2 * v n : ℕ) : ℝ) := by
      push_cast at hn ⊢; linarith
    exact_mod_cast hcast
  have h2 : ∀ᶠ n : ℕ in atTop, v (n + 1) ≤ 2 * v n := by
    have hlt := hgap.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [hlt] with n hn
    rw [div_lt_iff₀ (hv_pos n)] at hn
    have hcast : (v (n + 1) : ℝ) ≤ ((2 * v n : ℕ) : ℝ) := by push_cast at hn ⊢; linarith
    exact_mod_cast hcast
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp h2
  -- Show countA v k ≤ 4 * √k for sufficiently large k
  have hA_bound : ∀ n ≥ max N1 (N2 + 1),
      ((n + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (v n : ℝ) := by
    intro n hn
    let k := v n
    let m := countA v (2 * k)
    have hm_ge : n + 1 ≤ m := by
      have h1 := countA_apply hv h0 n
      have hmo := countA_mono hv h0 (show k ≤ 2 * k by omega)
      dsimp [k, m] at *
      omega
    have hm1 : N1 ≤ m := by omega
    have hm2 : N2 ≤ m - 1 := by omega
    have hvm_gt : 2 * k < v m := by
      by_contra hle
      push Not at hle
      have := (le_iff_lt_countA hv h0 (2 * k) m).mp hle
      omega
    have hvm_prev : v (m - 1) ≤ 2 * k := by
      have hlt : m - 1 < m := by omega
      exact (le_iff_lt_countA hv h0 (2 * k) (m - 1)).mpr hlt
    have hvm_le : v m ≤ 4 * k := by
      have hs := hN2 (m - 1) hm2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hs
      omega
    have hk_le : k ≤ v m / 2 := by omega
    have hR_le : countR v (v m) ≤ 4 * v m := by
      have hd := countR_add_diag hv h0 (v m)
      have hp := hN1 m hm1
      omega
    have hsq : (countA v k) ^ 2 ≤ 16 * k := by
      calc
        (countA v k) ^ 2 ≤ (countA v (v m / 2)) ^ 2 :=
          Nat.pow_le_pow_left (countA_mono hv h0 hk_le) 2
        _ ≤ countR v (v m) := countA_half_sq_le_countR hv h0 (v m)
        _ ≤ 4 * v m := hR_le
        _ ≤ 16 * k := by omega
    rw [show countA v k = n + 1 from countA_apply hv h0 n] at hsq
    have hsqR : (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (4 * Real.sqrt (v n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num
      exact_mod_cast hsq
    nlinarith [Real.sqrt_nonneg (v n : ℝ)]
  have hv_atTop : Tendsto (fun n : ℕ => (v n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (by have := hge n; omega : n ≤ v n))
      tendsto_natCast_atTop_atTop
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (v n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hv_atTop
  have hfour_div : Tendsto (fun n : ℕ => 4 / Real.sqrt (v n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hterm_zero : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (v n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hfour_div
    filter_upwards [eventually_ge_atTop (max N1 (N2 + 1))] with n hn
    have hb := hA_bound n hn
    have hvs : 0 < Real.sqrt (v n : ℝ) := Real.sqrt_pos.mpr (hv_pos n)
    rw [div_le_div_iff₀ (hv_pos n) hvs]
    have hsq : Real.sqrt (v n : ℝ) * Real.sqrt (v n : ℝ) = (v n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt (hv_pos n))
    nlinarith
  have hdiag_zero : Tendsto (fun n : ℕ => (countA v (v n / 2) : ℝ) / (v n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hterm_zero
    filter_upwards with n
    have hle : countA v (v n / 2) ≤ n + 1 := by
      rw [← countA_apply hv h0 n]
      exact countA_mono hv h0 (Nat.div_le_self _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt (hv_pos n))
  have hP_one : Tendsto (fun n : ℕ => (countP v (v n) : ℝ) / (v n : ℝ)) atTop (𝓝 1) := by
    have hsub := hpairs.sub hterm_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun n => ?_
    rw [pairsFn_eq_countP hv h0 n, Nat.cast_add, add_div, add_sub_cancel_right]
  have hR_two : Tendsto (fun n : ℕ => (countR v (v n) : ℝ) / (v n : ℝ)) atTop (𝓝 2) := by
    have hcomb := (hP_one.const_mul 2).sub hdiag_zero
    rw [mul_one, sub_zero] at hcomb
    refine hcomb.congr fun n => ?_
    have hd : (countR v (v n) : ℝ) + (countA v (v n / 2) : ℝ) = 2 * (countP v (v n) : ℝ) := by
      exact_mod_cast countR_add_diag hv h0 (v n)
    have hvn : (v n : ℝ) ≠ 0 := (hv_pos n).ne'
    field_simp
    linarith
  -- Extend from v n to all x → atTop
  let idx (x : ℝ) : ℕ := countA v ⌊x⌋₊ - 1
  have hidx_atTop : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨(v M : ℝ), fun x hx => ?_⟩
    have hfl : v M ≤ ⌊x⌋₊ := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hx)).mpr hx
    have hlt : M < countA v ⌊x⌋₊ := (le_iff_lt_countA hv h0 ⌊x⌋₊ M).mp hfl
    dsimp [idx]; omega
  have hlow : Tendsto (fun x : ℝ => (countR v (v (idx x)) : ℝ) / (v (idx x + 1) : ℝ)) atTop (𝓝 2) := by
    have h1' : Tendsto (fun n : ℕ => ((countR v (v n) : ℝ) / (v n : ℝ)) *
        ((v (n + 1) : ℝ) / (v n : ℝ))⁻¹) atTop (𝓝 (2 * 1⁻¹)) :=
      hR_two.mul (hgap.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h1'
    refine (h1'.comp hidx_atTop).congr fun x => ?_
    dsimp [Function.comp]
    have hvn : (v (idx x) : ℝ) ≠ 0 := (hv_pos _).ne'
    have hvn1 : (v (idx x + 1) : ℝ) ≠ 0 := (hv_pos _).ne'
    field_simp
  have hhigh : Tendsto (fun x : ℝ => (countR v (v (idx x + 1)) : ℝ) / (v (idx x) : ℝ)) atTop (𝓝 2) := by
    have h1' : Tendsto (fun n : ℕ => ((countR v (v (n + 1)) : ℝ) / (v (n + 1) : ℝ)) *
        ((v (n + 1) : ℝ) / (v n : ℝ))) atTop (𝓝 (2 * 1)) :=
      (hR_two.comp (tendsto_add_atTop_nat 1)).mul hgap
    rw [mul_one] at h1'
    refine (h1'.comp hidx_atTop).congr fun x => ?_
    dsimp [Function.comp]
    have hvn : (v (idx x) : ℝ) ≠ 0 := (hv_pos _).ne'
    have hvn1 : (v (idx x + 1) : ℝ) ≠ 0 := (hv_pos _).ne'
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop (v 0 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (hv_pos 0) hx
    have hfl0 : v 0 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hx
    have hApos : 0 < countA v ⌊x⌋₊ := (le_iff_lt_countA hv h0 ⌊x⌋₊ 0).mp hfl0
    have hle1 : v (idx x) ≤ ⌊x⌋₊ :=
      (le_iff_lt_countA hv h0 ⌊x⌋₊ (idx x)).mpr (by dsimp [idx]; omega)
    have hlt2 : ⌊x⌋₊ < v (idx x + 1) := by
      by_contra hge2
      push Not at hge2
      have := (le_iff_lt_countA hv h0 ⌊x⌋₊ (idx x + 1)).mp hge2
      dsimp [idx] at this; omega
    have hx_lt : x < (v (idx x + 1) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hlt2)
    have hRle : (countR v (v (idx x)) : ℝ) ≤ (countR v ⌊x⌋₊ : ℝ) :=
      by exact_mod_cast countR_mono hv h0 hle1
    calc
      (countR v (v (idx x)) : ℝ) / (v (idx x + 1) : ℝ)
          ≤ (countR v ⌊x⌋₊ : ℝ) / (v (idx x + 1) : ℝ) :=
        div_le_div_of_nonneg_right hRle (le_of_lt (hv_pos _))
      _ ≤ (countR v ⌊x⌋₊ : ℝ) / x :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx0 hx_lt.le
  · filter_upwards [eventually_ge_atTop (v 0 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (hv_pos 0) hx
    have hfl0 : v 0 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hx
    have hApos : 0 < countA v ⌊x⌋₊ := (le_iff_lt_countA hv h0 ⌊x⌋₊ 0).mp hfl0
    have hle1 : v (idx x) ≤ ⌊x⌋₊ :=
      (le_iff_lt_countA hv h0 ⌊x⌋₊ (idx x)).mpr (by dsimp [idx]; omega)
    have hlt2 : ⌊x⌋₊ < v (idx x + 1) := by
      by_contra hge2
      push Not at hge2
      have := (le_iff_lt_countA hv h0 ⌊x⌋₊ (idx x + 1)).mp hge2
      dsimp [idx] at this; omega
    have hx_ge : (v (idx x) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hle1) (Nat.floor_le hx0.le)
    have hRle : (countR v ⌊x⌋₊ : ℝ) ≤ (countR v (v (idx x + 1)) : ℝ) :=
      by exact_mod_cast countR_mono hv h0 hlt2.le
    calc
      (countR v ⌊x⌋₊ : ℝ) / x
          ≤ (countR v ⌊x⌋₊ : ℝ) / (v (idx x) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hv_pos _) hx_ge
      _ ≤ (countR v (v (idx x + 1)) : ℝ) / (v (idx x) : ℝ) :=
        div_le_div_of_nonneg_right hRle (le_of_lt (hv_pos _))

private theorem tendsto_sqrt_laplace {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    (hR : Tendsto (fun x : ℝ => (countR v ⌊x⌋₊ : ℝ) / x) atTop (𝓝 2)) :
    Tendsto (fun t : ℝ => Real.sqrt t * (∑' k : ℕ, Real.exp (-t * (v k : ℝ))))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  let f (t : ℝ) : ℝ := ∑' k : ℕ, Real.exp (-t * (v k : ℝ))
  -- Uniform bound on countR v ⌊x⌋₊ / x for x > 0
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hR.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)))
  let B := max X0 2
  let M : ℝ := max 3 ((countR v ⌊B⌋₊ : ℝ) / 2)
  have hM_bound : ∀ x : ℝ, 0 < x → (countR v ⌊x⌋₊ : ℝ) / x ≤ M := by
    intro x hx
    by_cases hgeB : B ≤ x
    · exact le_trans (hX0 x (le_trans (le_max_left _ _) hgeB)).le (le_max_left _ _)
    · push Not at hgeB
      by_cases hlt2 : x < 2
      · have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt hx.le).mpr hlt2
        rw [countR_eq_zero_of_lt_two hv h0 hfl]
        simp only [Nat.cast_zero, zero_div]
        exact le_trans (by norm_num) (le_max_left _ _)
      · push Not at hlt2
        have hfl : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hgeB.le
        have hRle : (countR v ⌊x⌋₊ : ℝ) ≤ (countR v ⌊B⌋₊ : ℝ) :=
          by exact_mod_cast countR_mono hv h0 hfl
        exact le_trans (div_le_div₀ (Nat.cast_nonneg _) hRle (by norm_num) hlt2) (le_max_right _ _)
  -- Rewrite t * (f t)^2 as ∫ y in Ioi 0, y * exp (-y) * (countR v ⌊y/t⌋₊ / (y/t))
  have hrewrite : ∀ t : ℝ, 0 < t →
      t * (f t) ^ 2 = ∫ y in Ioi (0 : ℝ), y * Real.exp (-y) * ((countR v ⌊y / t⌋₊ : ℝ) / (y / t)) := by
    intro t ht
    have hlap := (laplace_R hv h0 ht).2
    have hscale := integral_comp_scale_Ioi ht (fun x => t * Real.exp (-t * x) * (countR v ⌊x⌋₊ : ℝ))
    rw [hlap] at hscale
    rw [← hscale]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy0 : (0 : ℝ) < y := hy
    rw [show -t * (y / t) = -y by field_simp [ht.ne']]
    field_simp [ht.ne', hy0.ne']
  have hmeasR : Measurable (fun x : ℝ => (countR v ⌊x⌋₊ : ℝ)) :=
    ((countR_mono hv h0).comp Nat.floor_mono |> Monotone.comp Nat.mono_cast).measurable
  have ht_sq : Tendsto (fun t : ℝ => t * (f t) ^ 2) (𝓝[>] 0) (𝓝 2) := by
    have hdom : Tendsto (fun t : ℝ => ∫ y in Ioi (0 : ℝ),
        y * Real.exp (-y) * ((countR v ⌊y / t⌋₊ : ℝ) / (y / t)))
        (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), y * Real.exp (-y) * 2)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => M * (y * Real.exp (-y))) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        have hm1 : Measurable (fun y : ℝ => (countR v ⌊y / t⌋₊ : ℝ)) :=
          hmeasR.comp (measurable_id.div_const t)
        exact ((measurable_id.mul measurable_id.neg.exp).mul
          (hm1.div (measurable_id.div_const t))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := ht
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := hy
        have hyt : 0 < y / t := div_pos hy0 ht0
        rw [Real.norm_of_nonneg (by positivity)]
        have hb := hM_bound (y / t) hyt
        have hye : 0 ≤ y * Real.exp (-y) := by positivity
        nlinarith
      · exact integrableOn_Ioi_y_exp_neg.const_mul M
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := hy
        have hdiv : Tendsto (fun t : ℝ => y / t) (𝓝[>] 0) atTop :=
          Tendsto.const_mul_atTop hy0 tendsto_inv_nhdsGT_zero
        exact (hR.comp hdiv).const_mul (y * Real.exp (-y))
    have hval : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y) * 2 = 2 := by
      rw [integral_mul_const, integral_Ioi_y_exp_neg, one_mul]
    rw [hval] at hdom
    refine hdom.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hrewrite t ht).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 2).comp ht_sq
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hf0 : 0 ≤ f t := tsum_nonneg fun _ => Real.exp_nonneg _
  dsimp [Function.comp]
  rw [Real.sqrt_mul ht0.le, Real.sqrt_sq hf0]

private theorem tauberian_continuous {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    (hL : Tendsto (fun t : ℝ => Real.sqrt t * (∑' k : ℕ, Real.exp (-t * (v k : ℝ))))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)))
    (h : ℝ → ℝ) (hcont : ContinuousOn h (Icc 0 1)) :
    let g := fun t y : ℝ => Real.sqrt t * (countA v ⌊y / t⌋₊ : ℝ)
    let c : ℝ := 2 * Real.sqrt 2 / Real.sqrt Real.pi
    Tendsto (fun t : ℝ => ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * g t y)
      (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y))) := by
  intro g c
  let f (t : ℝ) : ℝ := ∑' k : ℕ, Real.exp (-t * (v k : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hmeasA : Measurable (fun x : ℝ => (countA v ⌊x⌋₊ : ℝ)) :=
    ((countA_mono hv h0).comp Nat.floor_mono |> Monotone.comp Nat.mono_cast).measurable
  -- Integrability and value for exponential monomials exp (-(m : ℝ) * y) * g t y
  have hmono_int : ∀ (m : ℕ) (_ : 0 < m) (t : ℝ) (_ : 0 < t),
      IntegrableOn (fun y : ℝ => Real.exp (-((m : ℝ) * y)) * g t y) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * y)) * g t y =
        (Real.sqrt ((m : ℝ) * t) * f ((m : ℝ) * t)) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    intro m hm t ht
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmt : 0 < (m : ℝ) * t := mul_pos hm0 ht
    obtain ⟨hint, hval⟩ := laplace_A hv h0 hmt
    have hmeas_g : Measurable (fun y : ℝ => Real.exp (-((m : ℝ) * y)) * g t y) := by
      dsimp [g]
      exact (((measurable_const.mul measurable_id).neg).exp).mul
        (measurable_const.mul (hmeasA.comp (measurable_id.div_const t)))
    -- Change of variable y = t * x
    have hint_g : IntegrableOn (fun y : ℝ => Real.exp (-((m : ℝ) * y)) * g t y) (Ioi 0) := by
      have hscaled : IntegrableOn (fun x : ℝ =>
          Real.exp (-((m : ℝ) * t) * x) * (countA v ⌊x⌋₊ : ℝ)) (Ioi 0) := by
        refine IntegrableOn.congr_fun (hint.const_mul ((m : ℝ) * t)⁻¹) (fun x _ => ?_) measurableSet_Ioi
        field_simp [hmt.ne']
      have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (f := fun y : ℝ => Real.exp (-((m : ℝ) * y)) * g t y) (c := (0 : ℝ)) ht).mp
      rw [mul_zero] at hcomp
      apply hcomp
      refine IntegrableOn.congr_fun (hscaled.const_mul (Real.sqrt t)) (fun x _ => ?_) measurableSet_Ioi
      dsimp [g]
      rw [mul_div_cancel_left₀ x ht.ne']
      ring_nf
    have hval_g : ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * y)) * g t y =
        (Real.sqrt ((m : ℝ) * t) * f ((m : ℝ) * t)) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsc := integral_comp_scale_Ioi ht (fun x => Real.exp (-((m : ℝ) * (t * x))) *
        (Real.sqrt t * (countA v ⌊x⌋₊ : ℝ)))
      have hlhs : ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * (t * (y / t)))) *
          (Real.sqrt t * (countA v ⌊y / t⌋₊ : ℝ)) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * y)) * g t y := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y _
        dsimp [g]
        rw [mul_div_cancel₀ y ht.ne']
      rw [hlhs] at hsc
      rw [hsc]
      have hrhs : ∫ x in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * (t * x))) *
          (Real.sqrt t * (countA v ⌊x⌋₊ : ℝ)) =
          (Real.sqrt t / ((m : ℝ) * t)) * ∫ x in Ioi (0 : ℝ),
            ((m : ℝ) * t) * Real.exp (-((m : ℝ) * t) * x) * (countA v ⌊x⌋₊ : ℝ) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        dsimp only
        rw [show -((m : ℝ) * (t * x)) = -((m : ℝ) * t) * x by ring]
        field_simp [hmt.ne']
      rw [hrhs, hval, Real.sqrt_mul hm0.le]
      dsimp [f]
      have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
      have ht_ne : t ≠ 0 := ht.ne'
      have hms_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
      field_simp [hm_ne, ht_ne, hms_ne]
    exact ⟨hint_g, hval_g⟩
  -- Limit for every monomial k : ℕ (exponent k + 1)
  have hmono_lim : ∀ k : ℕ,
      Tendsto (fun t : ℝ => ∫ y in Ioi (0 : ℝ),
          Real.exp (-y) * (Real.exp (-y)) ^ k * g t y)
        (𝓝[>] 0)
        (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-y)) ^ k * (c * Real.sqrt y))) := by
    intro k
    let m := k + 1
    have hm : 0 < m := Nat.succ_pos k
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have heq_exp (y : ℝ) : Real.exp (-y) * (Real.exp (-y)) ^ k = Real.exp (-((m : ℝ) * y)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; dsimp [m]; push_cast; ring
    have hrhs : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-y)) ^ k * (c * Real.sqrt y) =
        Real.sqrt 2 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      calc
        _ = c * ∫ y in Ioi (0 : ℝ), Real.exp (-((m : ℝ) * y)) * Real.sqrt y := by
          rw [← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y _
          dsimp only
          rw [heq_exp y]; ring
        _ = c * (Real.sqrt Real.pi / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by
          rw [integral_exp_neg_mul_Ioi_sqrt hm]
        _ = Real.sqrt 2 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
          dsimp [c]
          have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hpi]
    rw [hrhs]
    have hmt_tend : Tendsto (fun t : ℝ => (m : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (continuous_const_mul (m : ℝ)).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hm0 ht
    have hlim := ((hL.comp hmt_tend).div_const ((m : ℝ) * Real.sqrt (m : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp [Function.comp]
    rw [← (hmono_int m hm t ht).2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only
    rw [heq_exp y]
  -- Limit for every polynomial P
  have hpoly_lim : ∀ P : Polynomial ℝ,
      Tendsto (fun t : ℝ => ∫ y in Ioi (0 : ℝ),
          Real.exp (-y) * P.eval (Real.exp (-y)) * g t y)
        (𝓝[>] 0)
        (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-y) * P.eval (Real.exp (-y)) * (c * Real.sqrt y))) := by
    intro P
    have hsum_t : ∀ t : ℝ, 0 < t →
        ∫ y in Ioi (0 : ℝ), Real.exp (-y) * P.eval (Real.exp (-y)) * g t y =
          ∑ k ∈ P.support, P.coeff k * ∫ y in Ioi (0 : ℝ),
            Real.exp (-y) * (Real.exp (-y)) ^ k * g t y := by
      intro t ht
      have hterm_int : ∀ k ∈ P.support, IntegrableOn (fun y : ℝ =>
          P.coeff k * (Real.exp (-y) * (Real.exp (-y)) ^ k * g t y)) (Ioi 0) := by
        intro k _
        refine IntegrableOn.congr_fun ((hmono_int (k + 1) (Nat.succ_pos k) t ht).1.const_mul (P.coeff k))
          (fun y _ => ?_) measurableSet_Ioi
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2; push_cast; ring
      have h1 := integral_finsetSum P.support hterm_int
      simp_rw [integral_const_mul] at h1
      rw [← h1]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hsum_lim : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * P.eval (Real.exp (-y)) * (c * Real.sqrt y) =
        ∑ k ∈ P.support, P.coeff k * ∫ y in Ioi (0 : ℝ),
          Real.exp (-y) * (Real.exp (-y)) ^ k * (c * Real.sqrt y) := by
      have hterm_int : ∀ k ∈ P.support, IntegrableOn (fun y : ℝ =>
          P.coeff k * (Real.exp (-y) * (Real.exp (-y)) ^ k * (c * Real.sqrt y))) (Ioi 0) := by
        intro k _
        refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_sqrt (Nat.succ_pos k)).const_mul (P.coeff k * c))
          (fun y _ => ?_) measurableSet_Ioi
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have he : -(((k + 1 : ℕ) : ℝ) * y) = -y + (k : ℝ) * -y := by push_cast; ring
        rw [he]; ring
      have h1 := integral_finsetSum P.support hterm_int
      simp_rw [integral_const_mul] at h1
      rw [← h1]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum_lim]
    have htend : Tendsto (fun t : ℝ => ∑ k ∈ P.support, P.coeff k *
        ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-y)) ^ k * g t y)
        (𝓝[>] 0)
        (𝓝 (∑ k ∈ P.support, P.coeff k *
          ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-y)) ^ k * (c * Real.sqrt y))) :=
      tendsto_finsetSum _ fun k _ => (hmono_lim k).const_mul (P.coeff k)
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hsum_t t ht).symm
  -- Integrability of h(exp(-y)) * exp(-y) * g t y and limit function
  have hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Icc (0 : ℝ) 1, |h z| ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max K 0, le_max_right _ _, fun z hz => le_trans (by simpa [Real.norm_eq_abs] using hK z hz) (le_max_left _ _)⟩
  obtain ⟨Kh, hKh0, hKh⟩ := hbdd
  have hmeas_he : AEStronglyMeasurable (fun y : ℝ => h (Real.exp (-y))) (volume.restrict (Ioi 0)) := by
    have hcont_comp : ContinuousOn (fun y : ℝ => h (Real.exp (-y))) (Ioi 0) :=
      hcont.comp (Real.continuous_exp.comp continuous_neg).continuousOn
        (fun y hy => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y from hy])⟩)
    exact hcont_comp.aestronglyMeasurable measurableSet_Ioi
  have hint_h_g : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y)) * g t y) (Ioi 0) := by
    intro t ht
    have hbase := (hmono_int 1 one_pos t ht).1
    have hbase' : IntegrableOn (fun y : ℝ => Kh * (Real.exp (-y) * g t y)) (Ioi 0) := by
      refine IntegrableOn.congr_fun (hbase.const_mul Kh) (fun y _ => ?_) measurableSet_Ioi
      simp
    refine hbase'.mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun y : ℝ => Real.exp (-y)) (volume.restrict (Ioi 0)) :=
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun y : ℝ => g t y) (volume.restrict (Ioi 0)) :=
        (measurable_const.mul (hmeasA.comp (measurable_id.div_const t))).aestronglyMeasurable
      exact (hm1.mul hmeas_he).mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      have hg0 : 0 ≤ g t y := by dsimp [g]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hg0]
      have hb := hKh (Real.exp (-y)) hmem
      nlinarith [mul_nonneg (Real.exp_pos (-y)).le hg0]
  have hint_h_lim : IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) (Ioi 0) := by
    refine (integrableOn_Ioi_exp_neg_mul_sqrt.const_mul (Kh * c)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun y : ℝ => Real.exp (-y)) (volume.restrict (Ioi 0)) :=
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun y : ℝ => c * Real.sqrt y) (volume.restrict (Ioi 0)) :=
        (continuous_const.mul Real.continuous_sqrt).aestronglyMeasurable
      exact (hm1.mul hmeas_he).mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (mul_nonneg hc_pos.le (Real.sqrt_nonneg y))]
      have hb := hKh (Real.exp (-y)) hmem
      nlinarith [mul_nonneg (Real.exp_pos (-y)).le (mul_nonneg hc_pos.le (Real.sqrt_nonneg y))]
  -- Approximate h by polynomials P_- ≤ h ≤ P_+ on [0, 1]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (6 * Real.sqrt 2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (0 : ℝ) 1 h hcont η hη
  let P_lo : Polynomial ℝ := P - Polynomial.C η
  let P_hi : Polynomial ℝ := P + Polynomial.C η
  have hP_lo_le : ∀ z ∈ Icc (0 : ℝ) 1, P_lo.eval z ≤ h z := by
    intro z hz
    have h1 := abs_lt.mp (hP z hz)
    simp only [P_lo, Polynomial.eval_sub, Polynomial.eval_C]
    linarith
  have hP_hi_ge : ∀ z ∈ Icc (0 : ℝ) 1, h z ≤ P_hi.eval z := by
    intro z hz
    have h1 := abs_lt.mp (hP z hz)
    simp only [P_hi, Polynomial.eval_add, Polynomial.eval_C]
    linarith
  have hdiff_hi : ∀ z ∈ Icc (0 : ℝ) 1, P_hi.eval z - h z ≤ 2 * η := by
    intro z hz
    have h1 := abs_lt.mp (hP z hz)
    simp only [P_hi, Polynomial.eval_add, Polynomial.eval_C]
    linarith
  have hdiff_lo : ∀ z ∈ Icc (0 : ℝ) 1, h z - P_lo.eval z ≤ 2 * η := by
    intro z hz
    have h1 := abs_lt.mp (hP z hz)
    simp only [P_lo, Polynomial.eval_sub, Polynomial.eval_C]
    linarith
  have hint_P_g : ∀ (Q : Polynomial ℝ) (t : ℝ), 0 < t →
      IntegrableOn (fun y : ℝ => Real.exp (-y) * Q.eval (Real.exp (-y)) * g t y) (Ioi 0) := by
    intro Q t ht
    have hsum_int : IntegrableOn (fun y : ℝ => ∑ k ∈ Q.support,
        Q.coeff k * (Real.exp (-y) * (Real.exp (-y)) ^ k * g t y)) (Ioi 0) := by
      refine integrable_finsetSum Q.support fun k _ => ?_
      refine IntegrableOn.congr_fun ((hmono_int (k + 1) (Nat.succ_pos k) t ht).1.const_mul (Q.coeff k))
        (fun y _ => ?_) measurableSet_Ioi
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    refine hsum_int.congr_fun (fun y _ => ?_) measurableSet_Ioi
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  have hint_P_lim : ∀ Q : Polynomial ℝ,
      IntegrableOn (fun y : ℝ => Real.exp (-y) * Q.eval (Real.exp (-y)) * (c * Real.sqrt y)) (Ioi 0) := by
    intro Q
    have hsum_int : IntegrableOn (fun y : ℝ => ∑ k ∈ Q.support,
        Q.coeff k * (Real.exp (-y) * (Real.exp (-y)) ^ k * (c * Real.sqrt y))) (Ioi 0) := by
      refine integrable_finsetSum Q.support fun k _ => ?_
      refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_sqrt (Nat.succ_pos k)).const_mul (Q.coeff k * c))
        (fun y _ => ?_) measurableSet_Ioi
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have he : -(((k + 1 : ℕ) : ℝ) * y) = -y + (k : ℝ) * -y := by push_cast; ring
      rw [he]; ring
    refine hsum_int.congr_fun (fun y _ => ?_) measurableSet_Ioi
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  have hI_sqrt : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * (c * Real.sqrt y) = Real.sqrt 2 := by
    calc
      _ = c * ∫ y in Ioi (0 : ℝ), Real.exp (-y) * Real.sqrt y := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y _; ring
      _ = c * (Real.sqrt Real.pi / 2) := by rw [integral_Ioi_exp_neg_mul_sqrt]
      _ = Real.sqrt 2 := by
        dsimp [c]
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hpi]
  have hint_csqrt : IntegrableOn (fun y : ℝ => Real.exp (-y) * (c * Real.sqrt y)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_Ioi_exp_neg_mul_sqrt.const_mul c)
      (fun y _ => by ring) measurableSet_Ioi
  have hgap_hi : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * P_hi.eval (Real.exp (-y)) * (c * Real.sqrt y)) -
      (∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) ≤
      2 * η * Real.sqrt 2 := by
    rw [← integral_sub (hint_P_lim P_hi) hint_h_lim, ← hI_sqrt, ← integral_const_mul]
    refine setIntegral_mono_on ((hint_P_lim P_hi).sub hint_h_lim)
      (hint_csqrt.const_mul (2 * η))
      measurableSet_Ioi fun y hy => ?_
    have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y from hy])⟩
    have hd := hdiff_hi (Real.exp (-y)) hmem
    have hpos : 0 ≤ Real.exp (-y) * (c * Real.sqrt y) := by positivity
    nlinarith
  have hgap_lo : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) -
      (∫ y in Ioi (0 : ℝ), Real.exp (-y) * P_lo.eval (Real.exp (-y)) * (c * Real.sqrt y)) ≤
      2 * η * Real.sqrt 2 := by
    rw [← integral_sub hint_h_lim (hint_P_lim P_lo), ← hI_sqrt, ← integral_const_mul]
    refine setIntegral_mono_on (hint_h_lim.sub (hint_P_lim P_lo))
      (hint_csqrt.const_mul (2 * η))
      measurableSet_Ioi fun y hy => ?_
    have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y from hy])⟩
    have hd := hdiff_lo (Real.exp (-y)) hmem
    have hpos : 0 ≤ Real.exp (-y) * (c * Real.sqrt y) := by positivity
    nlinarith
  have hev_lo := (Metric.tendsto_nhds.mp (hpoly_lim P_lo)) (ε / 3) (by positivity)
  have hev_hi := (Metric.tendsto_nhds.mp (hpoly_lim P_hi)) (ε / 3) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hev_lo, hev_hi] with t ht hlo hhi
  have hle1 : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * P_lo.eval (Real.exp (-y)) * g t y ≤
      ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * g t y := by
    refine setIntegral_mono_on (hint_P_g P_lo t ht) (hint_h_g t ht) measurableSet_Ioi fun y hy => ?_
    have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y from hy])⟩
    have hg0 : 0 ≤ g t y := by dsimp [g]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_lo_le _ hmem) (Real.exp_pos _).le) hg0
  have hle2 : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * g t y ≤
      ∫ y in Ioi (0 : ℝ), Real.exp (-y) * P_hi.eval (Real.exp (-y)) * g t y := by
    refine setIntegral_mono_on (hint_h_g t ht) (hint_P_g P_hi t ht) measurableSet_Ioi fun y hy => ?_
    have hmem : Real.exp (-y) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y from hy])⟩
    have hg0 : 0 ≤ g t y := by dsimp [g]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_hi_ge _ hmem) (Real.exp_pos _).le) hg0
  rw [Real.dist_eq] at hlo hhi ⊢
  have hlo' := abs_lt.mp hlo
  have hhi' := abs_lt.mp hhi
  have h2eta : 2 * η * Real.sqrt 2 = ε / 3 := by
    dsimp [η]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2]
    ring
  rw [abs_lt]
  constructor <;> linarith

private theorem bump_integral_pos {y1 y2 : ℝ} (hy1 : 0 < y1) (hy : y1 < y2) :
    let a := Real.exp (-y2)
    let b := Real.exp (-y1)
    let h := fun z : ℝ => max 0 ((z - a) * (b - z))
    0 < ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) := by
  intro a b h
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hcont : Continuous (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y))) := by
    dsimp [h]; fun_prop
  have hnonneg : ∀ y : ℝ, 0 ≤ Real.exp (-y) * h (Real.exp (-y)) := fun y =>
    mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  have hsupp_int : IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y))) (Ioi 0) := by
    have hle : ∀ y ∈ Ioi (0 : ℝ), ‖Real.exp (-y) * h (Real.exp (-y))‖ ≤ Real.exp (-y) * 1 := by
      intro y hy
      rw [Real.norm_of_nonneg (hnonneg y)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      dsimp [h]
      apply max_le (by norm_num)
      have hz1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y from hy])
      have hz0 : 0 < Real.exp (-y) := Real.exp_pos _
      have ha0 : 0 < a := Real.exp_pos _
      have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith [sq_nonneg (Real.exp (-y) - (a + b) / 2)]
    have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-y) * 1) (Ioi 0) := by
      have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x) * 1) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => -u) (-1) x := (hasDerivAt_id x).neg
        have h2 : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (-(Real.exp (-x) * -1)) x := h1.exp.neg
        exact h2.congr_deriv (by ring)
      have htend : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) htend
    exact hint1.mono' hcont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hle y hy)
  have hpos_int : 0 < ∫ y in y1..y2, Real.exp (-y) * h (Real.exp (-y)) := by
    refine intervalIntegral.integral_pos hy hcont.continuousOn (fun y _ => hnonneg y) ?_
    refine ⟨(y1 + y2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply mul_pos (Real.exp_pos _)
    dsimp [h]
    apply lt_max_of_lt_right
    have hm1 : a < Real.exp (-((y1 + y2) / 2)) := Real.exp_lt_exp.mpr (by linarith)
    have hm2 : Real.exp (-((y1 + y2) / 2)) < b := Real.exp_lt_exp.mpr (by linarith)
    exact mul_pos (sub_pos.mpr hm1) (sub_pos.mpr hm2)
  rw [intervalIntegral.integral_of_le hy.le] at hpos_int
  have hsub : Ioc y1 y2 ⊆ Ioi (0 : ℝ) := fun y hy' => lt_trans hy1 hy'.1
  exact lt_of_lt_of_le hpos_int
    (setIntegral_mono_set hsupp_int (ae_of_all _ hnonneg) (Eventually.of_forall hsub))

private theorem tauberian_pointwise {v : ℕ → ℕ} (hv : StrictMono v) (h0 : 0 < v 0)
    (hL : Tendsto (fun t : ℝ => Real.sqrt t * (∑' k : ℕ, Real.exp (-t * (v k : ℝ))))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2))) :
    Tendsto (fun t : ℝ => Real.sqrt t * (countA v ⌊1 / t⌋₊ : ℝ))
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt 2 / Real.sqrt Real.pi)) := by
  let g (t y : ℝ) : ℝ := Real.sqrt t * (countA v ⌊y / t⌋₊ : ℝ)
  let c : ℝ := 2 * Real.sqrt 2 / Real.sqrt Real.pi
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hmeasA : Measurable (fun x : ℝ => (countA v ⌊x⌋₊ : ℝ)) :=
    ((countA_mono hv h0).comp Nat.floor_mono |> Monotone.comp Nat.mono_cast).measurable
  have hA_mono : Monotone (fun x : ℝ => (countA v ⌊x⌋₊ : ℝ)) :=
    Nat.mono_cast.comp ((countA_mono hv h0).comp Nat.floor_mono)
  have hg_mono : ∀ t : ℝ, 0 < t → Monotone (g t) := by
    intro t ht y1 y2 hy
    dsimp [g]
    exact mul_le_mul_of_nonneg_left (hA_mono (div_le_div_of_nonneg_right hy ht.le)) (Real.sqrt_nonneg t)
  -- Helper: integrability of exp(-y) * h(exp(-y)) * g t y and * (c * sqrt y) and * 1
  have hint_exp1 : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => -u) (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (-(Real.exp (-x) * -1)) x := h1.exp.neg
      exact h2.congr_deriv (by ring)
    have htend : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => (Real.exp_pos _).le) htend
  have hint_bump : ∀ (y1 y2 : ℝ), 0 < y1 → y1 < y2 →
      let a := Real.exp (-y2)
      let b := Real.exp (-y1)
      let h := fun z : ℝ => max 0 ((z - a) * (b - z))
      IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y))) (Ioi 0) ∧
      IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y)) * g t y) (Ioi 0)) := by
    intro y1 y2 hy1 hy2 a b h
    have hcont : Continuous h := by dsimp [h]; fun_prop
    have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
    have hle1 : ∀ y : ℝ, 0 < y → 0 ≤ h (Real.exp (-y)) ∧ h (Real.exp (-y)) ≤ 1 := by
      intro y hy
      refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
      have hz1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hz0 : 0 < Real.exp (-y) := Real.exp_pos _
      have ha0 : 0 < a := Real.exp_pos _
      have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith [sq_nonneg (Real.exp (-y) - (a + b) / 2)]
    have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y))) (Ioi 0) := by
      refine hint_exp1.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hb := hle1 y hy
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hb.1)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hb.2
    have hint2 : IntegrableOn (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) (Ioi 0) := by
      refine (integrableOn_Ioi_exp_neg_mul_sqrt.const_mul c).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hb := hle1 y hy
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (Real.exp_pos (-y)).le (mul_nonneg hc_pos.le (Real.sqrt_nonneg y))]
    refine ⟨hint1, hint2, fun t ht => ?_⟩
    have hlapA := (laplace_A hv h0 ht).1
    have hbase : IntegrableOn (fun y : ℝ => Real.exp (-y) * g t y) (Ioi 0) := by
      have hsc : IntegrableOn (fun x : ℝ => Real.exp (-t * x) * (Real.sqrt t * (countA v ⌊x⌋₊ : ℝ))) (Ioi 0) := by
        refine IntegrableOn.congr_fun (hlapA.const_mul (Real.sqrt t / t)) (fun x _ => ?_) measurableSet_Ioi
        field_simp [ht.ne']
      have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (f := fun y : ℝ => Real.exp (-y) * g t y) (c := (0 : ℝ)) ht).mp
      rw [mul_zero] at hcomp
      apply hcomp
      refine IntegrableOn.congr_fun hsc (fun x _ => ?_) measurableSet_Ioi
      dsimp [g]
      rw [mul_div_cancel_left₀ x ht.ne', neg_mul]
    refine hbase.mono' ?_ ?_
    · have hm1 : Measurable (fun y : ℝ => Real.exp (-y) * h (Real.exp (-y))) :=
        (Real.continuous_exp.comp continuous_neg).measurable.mul
          (hcont.measurable.comp (Real.continuous_exp.comp continuous_neg).measurable)
      have hm2 : Measurable (fun y : ℝ => g t y) :=
        measurable_const.mul (hmeasA.comp (measurable_id.div_const t))
      exact (hm1.mul hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hb := hle1 y hy
      have hg0 : 0 ≤ g t y := by dsimp [g]; positivity
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (Real.exp_pos (-y)).le hg0]
  -- Support property of bump function
  have hbump_supp : ∀ (y1 y2 y : ℝ), y1 < y2 →
      let a := Real.exp (-y2)
      let b := Real.exp (-y1)
      let h := fun z : ℝ => max 0 ((z - a) * (b - z))
      0 < h (Real.exp (-y)) → y1 < y ∧ y < y2 := by
    intro y1 y2 y hy a b h hpos
    have hprod : 0 < (Real.exp (-y) - a) * (b - Real.exp (-y)) := by
      dsimp [h] at hpos
      exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
    have hlt1 : a < Real.exp (-y) := by
      by_contra hle; push Not at hle
      have h1 : Real.exp (-y) - a ≤ 0 := by linarith
      have h2 : 0 ≤ b - Real.exp (-y) := by linarith
      nlinarith
    have hlt2 : Real.exp (-y) < b := by
      by_contra hge; push Not at hge
      have h1 : 0 ≤ Real.exp (-y) - a := by linarith
      have h2 : b - Real.exp (-y) ≤ 0 := by linarith
      nlinarith
    exact ⟨by linarith [Real.exp_lt_exp.mp hlt2], by linarith [Real.exp_lt_exp.mp hlt1]⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Upper bound: g t 1 < c + ε eventually
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0, g t 1 < c + ε := by
    have hcont_r : ContinuousAt (fun δ : ℝ => c * Real.sqrt (1 + δ)) 0 := by fun_prop
    have h0' : c * Real.sqrt (1 + 0) < c + ε := by simp [hε]
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ c * Real.sqrt (1 + δ) < c + ε := by
      have hev := (hcont_r.tendsto).eventually (Iio_mem_nhds h0')
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨r / 2, by positivity, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    let a := Real.exp (-(1 + δ))
    let b := Real.exp (-1)
    let h := fun z : ℝ => max 0 ((z - a) * (b - z))
    have hcont_h : ContinuousOn h (Icc 0 1) := (by dsimp [h]; fun_prop : Continuous h).continuousOn
    obtain ⟨hint1, hint2, hint3⟩ := hint_bump 1 (1 + δ) one_pos (by linarith)
    have hIh_pos : 0 < ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) :=
      bump_integral_pos one_pos (by linarith)
    let Ih := ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y))
    have hlim_le : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y) ≤
        (c * Real.sqrt (1 + δ)) * Ih := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint2 (hint1.const_mul _) measurableSet_Ioi fun y _ => ?_
      by_cases hp : 0 < h (Real.exp (-y))
      · obtain ⟨_, hy2⟩ := hbump_supp 1 (1 + δ) y (by linarith) hp
        have hs : Real.sqrt y ≤ Real.sqrt (1 + δ) := Real.sqrt_le_sqrt hy2.le
        have hw : 0 ≤ Real.exp (-y) * h (Real.exp (-y)) := mul_nonneg (Real.exp_pos _).le hp.le
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hc_pos.le) hw]
      · have hz : h (Real.exp (-y)) = 0 := le_antisymm (not_lt.mp hp) (le_max_left _ _)
        simp [hz]
    have hlim_div : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) / Ih < c + ε :=
      lt_of_le_of_lt ((div_le_iff₀ hIh_pos).mpr hlim_le) hδ
    have htend := (tauberian_continuous hv h0 hL h hcont_h).div_const Ih
    filter_upwards [self_mem_nhdsWithin, htend.eventually (Iio_mem_nhds hlim_div)] with t ht hlt
    have hle_g : g t 1 * Ih ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * g t y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint1.const_mul _) (hint3 t ht) measurableSet_Ioi fun y _ => ?_
      by_cases hp : 0 < h (Real.exp (-y))
      · obtain ⟨hy1, _⟩ := hbump_supp 1 (1 + δ) y (by linarith) hp
        have hg_le : g t 1 ≤ g t y := hg_mono t ht hy1.le
        have hw : 0 ≤ Real.exp (-y) * h (Real.exp (-y)) := mul_nonneg (Real.exp_pos _).le hp.le
        nlinarith [mul_le_mul_of_nonneg_left hg_le hw]
      · have hz : h (Real.exp (-y)) = 0 := le_antisymm (not_lt.mp hp) (le_max_left _ _)
        simp [hz]
    exact lt_of_le_of_lt ((le_div_iff₀ hIh_pos).mpr hle_g) hlt
  -- Lower bound: c - ε < g t 1 eventually
  have hlower : ∀ᶠ t : ℝ in 𝓝[>] 0, c - ε < g t 1 := by
    have hcont_r : ContinuousAt (fun δ : ℝ => c * Real.sqrt (1 - δ)) 0 := by fun_prop
    have h0' : c - ε < c * Real.sqrt (1 - 0) := by simp [hε]
    obtain ⟨δ, hδpos, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ c - ε < c * Real.sqrt (1 - δ) := by
      have hev := (hcont_r.tendsto).eventually (Ioi_mem_nhds h0')
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
      let δ := min (r / 2) (1 / 2)
      refine ⟨δ, by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let a := Real.exp (-1)
    let b := Real.exp (-(1 - δ))
    let h := fun z : ℝ => max 0 ((z - a) * (b - z))
    have hcont_h : ContinuousOn h (Icc 0 1) := (by dsimp [h]; fun_prop : Continuous h).continuousOn
    obtain ⟨hint1, hint2, hint3⟩ := hint_bump (1 - δ) 1 (by linarith) (by linarith)
    have hIh_pos : 0 < ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) :=
      bump_integral_pos (by linarith) (by linarith)
    let Ih := ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y))
    have hlim_ge : (c * Real.sqrt (1 - δ)) * Ih ≤
        ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint1.const_mul _) hint2 measurableSet_Ioi fun y _ => ?_
      by_cases hp : 0 < h (Real.exp (-y))
      · obtain ⟨hy1, _⟩ := hbump_supp (1 - δ) 1 y (by linarith) hp
        have hs : Real.sqrt (1 - δ) ≤ Real.sqrt y := Real.sqrt_le_sqrt hy1.le
        have hw : 0 ≤ Real.exp (-y) * h (Real.exp (-y)) := mul_nonneg (Real.exp_pos _).le hp.le
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hc_pos.le) hw]
      · have hz : h (Real.exp (-y)) = 0 := le_antisymm (not_lt.mp hp) (le_max_left _ _)
        simp [hz]
    have hlim_div : c - ε < (∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * (c * Real.sqrt y)) / Ih :=
      lt_of_lt_of_le hδ ((le_div_iff₀ hIh_pos).mpr hlim_ge)
    have htend := (tauberian_continuous hv h0 hL h hcont_h).div_const Ih
    filter_upwards [self_mem_nhdsWithin, htend.eventually (Ioi_mem_nhds hlim_div)] with t ht hgt
    have hge_g : ∫ y in Ioi (0 : ℝ), Real.exp (-y) * h (Real.exp (-y)) * g t y ≤ g t 1 * Ih := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint3 t ht) (hint1.const_mul _) measurableSet_Ioi fun y _ => ?_
      by_cases hp : 0 < h (Real.exp (-y))
      · obtain ⟨_, hy2⟩ := hbump_supp (1 - δ) 1 y (by linarith) hp
        have hg_le : g t y ≤ g t 1 := hg_mono t ht hy2.le
        have hw : 0 ≤ Real.exp (-y) * h (Real.exp (-y)) := mul_nonneg (Real.exp_pos _).le hp.le
        nlinarith [mul_le_mul_of_nonneg_left hg_le hw]
      · have hz : h (Real.exp (-y)) = 0 := le_antisymm (not_lt.mp hp) (le_max_left _ _)
        simp [hz]
    exact lt_of_lt_of_le hgt ((div_le_iff₀ hIh_pos).mpr hge_g)
  filter_upwards [hlower, hupper] with t hl hu
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end OMA.P_oeis_a390642_R1_H2

theorem OMA.solution : OMA.R_oeis_a390642_R1.H2 := by
  intro u hu0 hmono hgap hpairs
  let v (j : ℕ) : ℕ := u (j + 1)
  have hv : StrictMono v := fun i j hij => hmono (Nat.succ_lt_succ hij)
  have h0 : 0 < v 0 := by
    have := hmono (Nat.zero_lt_one)
    dsimp [v]; omega
  have hR := OMA.P_oeis_a390642_R1_H2.tendsto_countR_div_self hv h0 hgap hpairs
  have hL := OMA.P_oeis_a390642_R1_H2.tendsto_sqrt_laplace hv h0 hR
  have hpt := OMA.P_oeis_a390642_R1_H2.tauberian_pointwise hv h0 hL
  -- Plug in t = (u n : ℝ)⁻¹ for n ≥ 1
  have hu_atTop : Tendsto (fun n : ℕ => (u n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast hmono.id_le n) tendsto_natCast_atTop_atTop
  have hinv_tend : Tendsto (fun n : ℕ => (u n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hu_atTop
  have hseq := hpt.comp hinv_tend
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / Real.sqrt (u n : ℝ)) atTop
      (𝓝 (2 * Real.sqrt 2 / Real.sqrt Real.pi)) := by
    refine hseq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [Function.comp]
    have hun : u n = v (n - 1) := by dsimp [v]; rw [Nat.sub_add_cancel hn]
    have hfl : ⌊1 / (u n : ℝ)⁻¹⌋₊ = u n := by
      rw [one_div, inv_inv, Nat.floor_natCast]
    rw [hfl, hun, OMA.P_oeis_a390642_R1_H2.countA_apply hv h0 (n - 1),
      Nat.sub_add_cancel hn, ← hun, Real.sqrt_inv, inv_mul_eq_div]
  let c : ℝ := 2 * Real.sqrt 2 / Real.sqrt Real.pi
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcsq : c ^ 2 = 8 / Real.pi := by
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
    ring
  have hsq_lim : Tendsto (fun n : ℕ => ((n : ℝ) / Real.sqrt (u n : ℝ)) ^ 2) atTop (𝓝 (8 / Real.pi)) := by
    rw [← hcsq]
    exact hratio.pow 2
  have hquot : Tendsto (fun n : ℕ => (u n : ℝ) / (Real.pi / 8 * (n : ℝ) ^ 2)) atTop (𝓝 1) := by
    have hinv := (hsq_lim.inv₀ (by positivity)).const_mul (8 / Real.pi)
    rw [mul_inv_cancel₀ (by positivity)] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hun_pos : (0 : ℝ) < (u n : ℝ) := by
      have h1 := hmono (show 0 < n by omega)
      exact_mod_cast (by omega : 0 < u n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_pow, Real.sq_sqrt hun_pos.le]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hun_pos.ne', hn_pos.ne', hpi]
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact hquot
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
