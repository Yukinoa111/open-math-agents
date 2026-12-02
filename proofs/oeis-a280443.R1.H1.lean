import OMAReductions.R_oeis_a280443_R1

-- Step oeis-a280443.R1.H1: hypothesis H1 of reduction oeis-a280443.R1
-- Credit: @Yukinoa111 (uses the interpolation observation from desk note #944411 by @Aranduil)

open Finset
open scoped BigOperators

namespace OMA.P_oeis_a280443_R1_H1

/-! ### Part 1: Euler numbers are integers and satisfy the telescoping congruence mod `m^(2k)` -/

private theorem euler_int (E : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0) :
    ∃ e : ℕ → ℤ, (∀ k, E k = (e k : ℚ)) ∧ e 0 = 1 ∧
      ∀ n : ℕ, 1 ≤ n → ∑ k ∈ range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℤ) * e k = 0 := by
  have hex : ∀ n : ℕ, ∃ z : ℤ, E n = (z : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact ⟨1, by simpa using hE0⟩
      | succ m =>
        have hrec := hE (m + 1) (Nat.succ_pos m)
        rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hrec
        choose f hf using fun (k : ℕ) (hk : k < m + 1) => ih k hk
        refine ⟨-(∑ k ∈ range (m + 1),
          ((Nat.choose (2 * (m + 1)) (2 * k) : ℕ) : ℤ) *
            if h : k < m + 1 then f k h else 0), ?_⟩
        have hsum : ∑ k ∈ range (m + 1),
            ((Nat.choose (2 * (m + 1)) (2 * k) : ℕ) : ℚ) * E k =
            ((∑ k ∈ range (m + 1),
              ((Nat.choose (2 * (m + 1)) (2 * k) : ℕ) : ℤ) *
                if h : k < m + 1 then f k h else 0 : ℤ) : ℚ) := by
          push_cast
          apply sum_congr rfl
          intro k hk
          have hlt : k < m + 1 := mem_range.mp hk
          rw [dif_pos hlt, hf k hlt]
        rw [hsum] at hrec
        push_cast at hrec ⊢
        linarith
  choose e he using hex
  refine ⟨e, he, ?_, ?_⟩
  · have : (e 0 : ℚ) = (1 : ℤ) := by rw [← he 0, hE0]; simp
    exact_mod_cast this
  · intro n hn
    have hrec := hE n hn
    have hcast : ((∑ k ∈ range (n + 1),
        ((Nat.choose (2 * n) (2 * k) : ℕ) : ℤ) * e k : ℤ) : ℚ) = 0 := by
      push_cast
      simpa only [← he] using hrec
    exact_mod_cast hcast

private theorem even_binom_sum (x : ℤ) (k : ℕ) :
    2 * ∑ l ∈ range (k + 1), ((Nat.choose (2 * k) (2 * l) : ℕ) : ℤ) * x ^ (2 * l) =
      (x + 1) ^ (2 * k) + (x - 1) ^ (2 * k) := by
  have hadd : (x + 1) ^ (2 * k) =
      ∑ i ∈ range (2 * k + 1), ((Nat.choose (2 * k) i : ℕ) : ℤ) * x ^ i := by
    rw [add_pow]
    apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_comm]
  have hsub : (x - 1) ^ (2 * k) =
      ∑ i ∈ range (2 * k + 1), ((Nat.choose (2 * k) i : ℕ) : ℤ) * x ^ i * (-1 : ℤ) ^ (2 * k - i) := by
    rw [sub_eq_add_neg, add_pow]
    apply sum_congr rfl
    intro i _
    ring
  rw [hadd, hsub, ← sum_add_distrib]
  have hcomb : ∑ i ∈ range (2 * k + 1),
      (((Nat.choose (2 * k) i : ℕ) : ℤ) * x ^ i +
        ((Nat.choose (2 * k) i : ℕ) : ℤ) * x ^ i * (-1 : ℤ) ^ (2 * k - i)) =
      ∑ i ∈ range (2 * k + 1),
        if Even i then 2 * (((Nat.choose (2 * k) i : ℕ) : ℤ) * x ^ i) else 0 := by
    apply sum_congr rfl
    intro i hi
    have hle : i ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hev : Even i
    · have hsub_ev : Even (2 * k - i) := by
        obtain ⟨r, rfl⟩ := hev
        exact ⟨k - r, by omega⟩
      rw [if_pos hev, hsub_ev.neg_one_pow]
      ring
    · have hodd : Odd (2 * k - i) := by
        rw [Nat.not_even_iff_odd] at hev
        obtain ⟨r, rfl⟩ := hev
        exact ⟨k - r - 1, by omega⟩
      rw [if_neg hev, hodd.neg_one_pow]
      ring
  rw [hcomb, ← sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij (fun l => 2 * l) ?_ ?_ ?_ ?_
  · intro l hl
    have hle : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨l, by omega⟩⟩
  · intro a _ b _ h; dsimp only at h; omega
  · intro i hi
    obtain ⟨hr, ⟨l, hl⟩⟩ := mem_filter.mp hi
    have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    refine ⟨l, mem_range.mpr (by omega), ?_⟩
    dsimp only; omega
  · intro l _; ring

private def altOddSum (m N : ℕ) : ℤ :=
  ∑ j ∈ range m, (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ N

private theorem altOddSum_zero {m : ℕ} (hm : Odd m) : altOddSum m 0 = 1 := by
  obtain ⟨q, rfl⟩ := hm
  unfold altOddSum
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega, sum_range_succ, sum_range_succ, ih]
    simp [pow_add]

private theorem altOddSum_telescope {m k : ℕ} (hm : Odd m) (hk : 1 ≤ k) :
    ∑ l ∈ range (k + 1), ((Nat.choose (2 * k) (2 * l) : ℕ) : ℤ) * altOddSum m (2 * l) =
      2 ^ (2 * k - 1) * (m : ℤ) ^ (2 * k) := by
  have h2 : 2 * ∑ l ∈ range (k + 1), ((Nat.choose (2 * k) (2 * l) : ℕ) : ℤ) * altOddSum m (2 * l) =
      (2 * (m : ℤ)) ^ (2 * k) := by
    calc
      _ = ∑ j ∈ range m, (-1 : ℤ) ^ j *
            (2 * ∑ l ∈ range (k + 1),
              ((Nat.choose (2 * k) (2 * l) : ℕ) : ℤ) * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * l)) := by
        simp only [altOddSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro l _
        ring
      _ = ∑ j ∈ range m, (-1 : ℤ) ^ j *
            (((2 * (j + 1) : ℕ) : ℤ) ^ (2 * k) + ((2 * j : ℕ) : ℤ) ^ (2 * k)) := by
        apply sum_congr rfl
        intro j _
        rw [even_binom_sum]
        congr 1
        have h1 : ((2 * j + 1 : ℕ) : ℤ) + 1 = ((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
        have h2' : ((2 * j + 1 : ℕ) : ℤ) - 1 = ((2 * j : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2']
      _ = (2 * (m : ℤ)) ^ (2 * k) := by
        have hgen : ∀ n : ℕ, ∑ j ∈ range n, (-1 : ℤ) ^ j *
              (((2 * (j + 1) : ℕ) : ℤ) ^ (2 * k) + ((2 * j : ℕ) : ℤ) ^ (2 * k)) =
            (-1 : ℤ) ^ (n - 1) * ((2 * n : ℕ) : ℤ) ^ (2 * k) := by
          intro n
          induction n with
          | zero =>
            simp only [range_zero, sum_empty, Nat.mul_zero, Nat.cast_zero]
            rw [zero_pow (by omega : 2 * k ≠ 0), mul_zero]
          | succ n ih =>
            rw [sum_range_succ, ih]
            cases n with
            | zero =>
              simp only [Nat.zero_add, Nat.sub_self, pow_zero, one_mul, Nat.mul_zero, Nat.cast_zero]
              rw [zero_pow (by omega : 2 * k ≠ 0), mul_zero, zero_add, add_zero]
            | succ n =>
              rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
              rw [show (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) by rw [pow_succ]; ring]
              ring
        rw [hgen m]
        obtain ⟨q, rfl⟩ := hm
        have hev : Even (2 * q + 1 - 1) := ⟨q, by omega⟩
        rw [hev.neg_one_pow, one_mul]
        push_cast; ring
  have hpow : (2 * (m : ℤ)) ^ (2 * k) = 2 * (2 ^ (2 * k - 1) * (m : ℤ) ^ (2 * k)) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
  linarith

private theorem euler_congr_altOddSum (e : ℕ → ℤ) (he0 : e 0 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℤ) * e k = 0)
    {m : ℕ} (hm : Odd m) (k : ℕ) :
    ((m : ℤ) ^ 2) ∣ altOddSum m (2 * k) - e k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [Nat.mul_zero, altOddSum_zero hm, he0, sub_self]
      exact dvd_zero _
    | succ k =>
      have htel := altOddSum_telescope hm (Nat.succ_pos k)
      have hrec := he (k + 1) (Nat.succ_pos k)
      have hdiff : ∑ l ∈ range (k + 2), ((Nat.choose (2 * (k + 1)) (2 * l) : ℕ) : ℤ) *
          (altOddSum m (2 * l) - e l) = 2 ^ (2 * (k + 1) - 1) * (m : ℤ) ^ (2 * (k + 1)) := by
        simp_rw [mul_sub, sum_sub_distrib]
        rw [htel, hrec, sub_zero]
      rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hdiff
      have hsum_dvd : ((m : ℤ) ^ 2) ∣ ∑ l ∈ range (k + 1),
          ((Nat.choose (2 * (k + 1)) (2 * l) : ℕ) : ℤ) * (altOddSum m (2 * l) - e l) :=
        Finset.dvd_sum fun l hl => dvd_mul_of_dvd_right (ih l (mem_range.mp hl)) _
      have hrhs_dvd : ((m : ℤ) ^ 2) ∣ 2 ^ (2 * (k + 1) - 1) * (m : ℤ) ^ (2 * (k + 1)) := by
        apply dvd_mul_of_dvd_right
        exact pow_dvd_pow (m : ℤ) (by omega)
      have hlast : altOddSum m (2 * (k + 1)) - e (k + 1) =
          2 ^ (2 * (k + 1) - 1) * (m : ℤ) ^ (2 * (k + 1)) -
          ∑ l ∈ range (k + 1), ((Nat.choose (2 * (k + 1)) (2 * l) : ℕ) : ℤ) *
            (altOddSum m (2 * l) - e l) := by linarith
      rw [hlast]
      exact dvd_sub hrhs_dvd hsum_dvd

private def halfLogDeriv (M k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * ∑ j ∈ range M, (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k)

private theorem pair_altOddSum {m k : ℕ} (hm : Odd m) (hk : 1 ≤ k) :
    (m : ℤ) ∣ altOddSum m (2 * k) - 2 * ∑ j ∈ range (m / 2),
      (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) := by
  let M := m / 2
  have hm_eq : m = 2 * M + 1 := by obtain ⟨q, rfl⟩ := hm; dsimp [M]; omega
  unfold altOddSum
  have hsplit : range m = range M ∪ ({M} ∪ Ico (M + 1) (2 * M + 1)) := by
    ext j
    simp only [mem_range, mem_union, mem_singleton, mem_Ico]
    omega
  have hd1 : Disjoint (range M) ({M} ∪ Ico (M + 1) (2 * M + 1)) := by
    rw [disjoint_left]; intro j hj1 hj2
    simp only [mem_range, mem_union, mem_singleton, mem_Ico] at hj1 hj2; omega
  have hd2 : Disjoint ({M} : Finset ℕ) (Ico (M + 1) (2 * M + 1)) := by
    rw [disjoint_left]; intro j hj1 hj2
    simp only [mem_singleton, mem_Ico] at hj1 hj2; omega
  rw [hsplit, sum_union hd1, sum_union hd2, sum_singleton]
  have hmid : (m : ℤ) ∣ (-1 : ℤ) ^ M * ((2 * M + 1 : ℕ) : ℤ) ^ (2 * k) := by
    rw [← hm_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self (m : ℤ) (by omega)) _
  have htail : ∑ j ∈ Ico (M + 1) (2 * M + 1), (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) =
      ∑ j ∈ range M, (-1 : ℤ) ^ (2 * M - j) * ((2 * (2 * M - j) + 1 : ℕ) : ℤ) ^ (2 * k) := by
    symm
    refine Finset.sum_nbij (fun j => 2 * M - j) ?_ ?_ ?_ ?_
    · intro j hj; have := mem_range.mp hj; exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      have := mem_range.mp ha; have := mem_range.mp hb; dsimp only at h; omega
    · intro j hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hj
      exact ⟨2 * M - j, mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro j _; rfl
  rw [htail]
  have hdiff_eq :
      (∑ j ∈ range M, (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) +
        ((-1 : ℤ) ^ M * ((2 * M + 1 : ℕ) : ℤ) ^ (2 * k) +
          ∑ j ∈ range M, (-1 : ℤ) ^ (2 * M - j) * ((2 * (2 * M - j) + 1 : ℕ) : ℤ) ^ (2 * k))) -
      2 * ∑ j ∈ range M, (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) =
      (-1 : ℤ) ^ M * ((2 * M + 1 : ℕ) : ℤ) ^ (2 * k) +
      ∑ j ∈ range M, (-1 : ℤ) ^ j *
        (((2 * (2 * M - j) + 1 : ℕ) : ℤ) ^ (2 * k) - ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k)) := by
    have hpar : ∀ j ∈ range M, (-1 : ℤ) ^ (2 * M - j) = (-1 : ℤ) ^ j := by
      intro j hj
      have hjM : j < M := mem_range.mp hj
      have hev : Even (2 * M - 2 * j) := ⟨M - j, by omega⟩
      calc
        (-1 : ℤ) ^ (2 * M - j) = (-1 : ℤ) ^ ((2 * M - 2 * j) + j) := by congr 1; omega
        _ = (-1 : ℤ) ^ (2 * M - 2 * j) * (-1 : ℤ) ^ j := pow_add _ _ _
        _ = (-1 : ℤ) ^ j := by rw [hev.neg_one_pow, one_mul]
    have htail2 : ∑ j ∈ range M, (-1 : ℤ) ^ (2 * M - j) * ((2 * (2 * M - j) + 1 : ℕ) : ℤ) ^ (2 * k) =
        ∑ j ∈ range M, (-1 : ℤ) ^ j * ((2 * (2 * M - j) + 1 : ℕ) : ℤ) ^ (2 * k) :=
      sum_congr rfl fun j hj => by rw [hpar j hj]
    rw [htail2]
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  rw [hdiff_eq]
  refine dvd_add hmid (Finset.dvd_sum fun j hj => ?_)
  have hjM : j < M := mem_range.mp hj
  apply dvd_mul_of_dvd_right
  have hneg : ((2 * (2 * M - j) + 1 : ℕ) : ℤ) = 2 * (m : ℤ) - ((2 * j + 1 : ℕ) : ℤ) := by
    have hnat : 2 * (2 * M - j) + 1 + (2 * j + 1) = 2 * m := by omega
    have hcast : ((2 * (2 * M - j) + 1 : ℕ) : ℤ) + ((2 * j + 1 : ℕ) : ℤ) = 2 * (m : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hev_pow : ((-( ((2 * j + 1 : ℕ) : ℤ))) ^ (2 * k)) = ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) := by
    rw [neg_pow, (even_two_mul k).neg_one_pow, one_mul]
  rw [← hev_pow, hneg]
  have hdvd : (m : ℤ) ∣ (2 * (m : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) - (-((2 * j + 1 : ℕ) : ℤ)) := by
    refine ⟨2, by ring⟩
  exact hdvd.trans (sub_dvd_pow_sub_pow _ _ (2 * k))

private theorem euler_congr_two_halfLogDeriv (e : ℕ → ℤ) (he0 : e 0 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℤ) * e k = 0)
    {m k : ℕ} (hm : Odd m) (hk : 1 ≤ k) :
    (m : ℤ) ∣ (-1 : ℤ) ^ k * e k - 2 * halfLogDeriv (m / 2) k := by
  have h1 : (m : ℤ) ∣ altOddSum m (2 * k) - e k :=
    (dvd_pow_self (m : ℤ) (by decide : 2 ≠ 0)).trans (euler_congr_altOddSum e he0 he hm k)
  have h2 := pair_altOddSum hm hk
  have h3 : (m : ℤ) ∣ e k - 2 * ∑ j ∈ range (m / 2),
      (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) := by
    have heq : e k - 2 * ∑ j ∈ range (m / 2), (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k) =
        (altOddSum m (2 * k) - 2 * ∑ j ∈ range (m / 2), (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k)) -
        (altOddSum m (2 * k) - e k) := by ring
    rw [heq]
    exact dvd_sub h2 h1
  have h4 := dvd_mul_of_dvd_right h3 ((-1 : ℤ) ^ k)
  have heq : (-1 : ℤ) ^ k * e k - 2 * halfLogDeriv (m / 2) k =
      (-1 : ℤ) ^ k * (e k - 2 * ∑ j ∈ range (m / 2), (-1 : ℤ) ^ j * ((2 * j + 1 : ℕ) : ℤ) ^ (2 * k)) := by
    unfold halfLogDeriv; ring
  rw [heq]
  exact h4

/-! ### Part 2: Power series product `F_r` and its logarithmic-derivative recurrence -/

private def HasLogDeriv {R : Type*} [CommRing R] (f : PowerSeries R) (L : ℕ → R) : Prop :=
  PowerSeries.coeff 0 f = 1 ∧
  ∀ n : ℕ, 1 ≤ n → (n : R) * PowerSeries.coeff n f =
    ∑ k ∈ Icc 1 n, L k * PowerSeries.coeff (n - k) f

private theorem hasLogDeriv_one {R : Type*} [CommRing R] :
    HasLogDeriv (1 : PowerSeries R) (fun _ => 0) := by
  refine ⟨by simp, fun n hn => ?_⟩
  simp [PowerSeries.coeff_one, show n ≠ 0 by omega]

private theorem hasLogDeriv_mul {R : Type*} [CommRing R] {f g : PowerSeries R} {Lf Lg : ℕ → R}
    (hf : HasLogDeriv f Lf) (hg : HasLogDeriv g Lg) :
    HasLogDeriv (f * g) (fun k => Lf k + Lg k) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hf.1, hg.1, mul_one]
  · have hmul (m : ℕ) : PowerSeries.coeff m (f * g) =
        ∑ i ∈ range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
    rw [hmul n, Finset.mul_sum]
    have hsplit : ∑ i ∈ range (n + 1), (n : R) * (PowerSeries.coeff i f * PowerSeries.coeff (n - i) g) =
        (∑ i ∈ Icc 1 n, ((i : R) * PowerSeries.coeff i f) * PowerSeries.coeff (n - i) g) +
        (∑ j ∈ Icc 1 n, PowerSeries.coeff (n - j) f * ((j : R) * PowerSeries.coeff j g)) := by
      have h1 : ∑ i ∈ range (n + 1), (n : R) * (PowerSeries.coeff i f * PowerSeries.coeff (n - i) g) =
          (∑ i ∈ range (n + 1), ((i : R) * PowerSeries.coeff i f) * PowerSeries.coeff (n - i) g) +
          (∑ i ∈ range (n + 1), PowerSeries.coeff i f * (((n - i : ℕ) : R) * PowerSeries.coeff (n - i) g)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hsum : (i : R) + ((n - i : ℕ) : R) = (n : R) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hle]
        rw [← hsum]; ring
      rw [h1]
      congr 1
      · rw [sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; have := mem_range.mp hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; dsimp only at h; omega
        · intro i hi; obtain ⟨h1', h2'⟩ := mem_Icc.mp hi
          exact ⟨i - 1, mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro i _; rfl
      · have href := Finset.sum_range_reflect
          (fun j => PowerSeries.coeff (n - j) f * ((j : R) * PowerSeries.coeff j g)) (n + 1)
        have hsym : ∑ i ∈ range (n + 1),
            PowerSeries.coeff i f * (((n - i : ℕ) : R) * PowerSeries.coeff (n - i) g) =
            ∑ j ∈ range (n + 1), PowerSeries.coeff (n - j) f * ((j : R) * PowerSeries.coeff j g) := by
          rw [← href]
          apply sum_congr rfl
          intro i hi
          have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have h1' : n + 1 - 1 - i = n - i := by omega
          have h2' : n - (n - i) = i := by omega
          rw [h1', h2']
        rw [hsym, sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; have := mem_range.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; dsimp only at h; omega
        · intro j hj; obtain ⟨h1', h2'⟩ := mem_Icc.mp hj
          exact ⟨j - 1, mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j _; rfl
    rw [hsplit]
    have hL : ∑ i ∈ Icc 1 n, ((i : R) * PowerSeries.coeff i f) * PowerSeries.coeff (n - i) g =
        ∑ k ∈ Icc 1 n, Lf k * PowerSeries.coeff (n - k) (f * g) := by
      have hsub1 : ∑ i ∈ Icc 1 n, ((i : R) * PowerSeries.coeff i f) * PowerSeries.coeff (n - i) g =
          ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 i,
            Lf k * (PowerSeries.coeff (i - k) f * PowerSeries.coeff (n - i) g) := by
        apply sum_congr rfl
        intro i hi
        rw [hf.2 i (mem_Icc.mp hi).1, Finset.sum_mul]
        apply sum_congr rfl; intro k _; ring
      rw [hsub1]
      have hswap : ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 i,
            Lf k * (PowerSeries.coeff (i - k) f * PowerSeries.coeff (n - i) g) =
          ∑ k ∈ Icc 1 n, ∑ i ∈ Icc k n,
            Lf k * (PowerSeries.coeff (i - k) f * PowerSeries.coeff (n - i) g) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_sigma, mem_Icc] at hx ⊢
          exact ⟨⟨hx.2.1, hx.2.2.trans hx.1.2⟩, ⟨hx.2.2, hx.1.2⟩⟩
        · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
          dsimp only at h
          cases h
          rfl
        · rintro ⟨y1, y2⟩ hy
          rw [Finset.mem_coe, mem_sigma, mem_Icc, mem_Icc] at hy
          exact ⟨⟨y2, y1⟩, Finset.mem_coe.mpr (mem_sigma.mpr
            ⟨mem_Icc.mpr ⟨hy.1.1.trans hy.2.1, hy.2.2⟩, mem_Icc.mpr ⟨hy.1.1, hy.2.1⟩⟩), rfl⟩
        · intro x _; rfl
      rw [hswap]
      apply sum_congr rfl
      intro k hk
      have hk_le : k ≤ n := (mem_Icc.mp hk).2
      rw [← Finset.mul_sum, hmul (n - k)]
      congr 1
      refine Finset.sum_nbij (fun i => i - k) ?_ ?_ ?_ ?_
      · intro i hi; obtain ⟨h1', h2'⟩ := mem_Icc.mp hi; exact mem_range.mpr (by omega)
      · intro a ha b hb h
        obtain ⟨ha1, _⟩ := mem_Icc.mp ha; obtain ⟨hb1, _⟩ := mem_Icc.mp hb
        dsimp only at h; omega
      · intro r hr; have hr' := mem_range.mp hr
        exact ⟨r + k, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro i hi; obtain ⟨h1', h2'⟩ := mem_Icc.mp hi
        rw [show n - k - (i - k) = n - i by omega]
    have hR : ∑ j ∈ Icc 1 n, PowerSeries.coeff (n - j) f * ((j : R) * PowerSeries.coeff j g) =
        ∑ k ∈ Icc 1 n, Lg k * PowerSeries.coeff (n - k) (f * g) := by
      have hsub2 : ∑ j ∈ Icc 1 n, PowerSeries.coeff (n - j) f * ((j : R) * PowerSeries.coeff j g) =
          ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 j,
            Lg k * (PowerSeries.coeff (n - j) f * PowerSeries.coeff (j - k) g) := by
        apply sum_congr rfl
        intro j hj
        rw [hg.2 j (mem_Icc.mp hj).1, Finset.mul_sum]
        apply sum_congr rfl; intro k _; ring
      rw [hsub2]
      have hswap : ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 j,
            Lg k * (PowerSeries.coeff (n - j) f * PowerSeries.coeff (j - k) g) =
          ∑ k ∈ Icc 1 n, ∑ j ∈ Icc k n,
            Lg k * (PowerSeries.coeff (n - j) f * PowerSeries.coeff (j - k) g) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_sigma, mem_Icc] at hx ⊢
          exact ⟨⟨hx.2.1, hx.2.2.trans hx.1.2⟩, ⟨hx.2.2, hx.1.2⟩⟩
        · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
          dsimp only at h
          cases h
          rfl
        · rintro ⟨y1, y2⟩ hy
          rw [Finset.mem_coe, mem_sigma, mem_Icc, mem_Icc] at hy
          exact ⟨⟨y2, y1⟩, Finset.mem_coe.mpr (mem_sigma.mpr
            ⟨mem_Icc.mpr ⟨hy.1.1.trans hy.2.1, hy.2.2⟩, mem_Icc.mpr ⟨hy.1.1, hy.2.1⟩⟩), rfl⟩
        · intro x _; rfl
      rw [hswap]
      apply sum_congr rfl
      intro k hk
      have hk_le : k ≤ n := (mem_Icc.mp hk).2
      rw [← Finset.mul_sum, hmul (n - k)]
      congr 1
      refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨h1', h2'⟩ := mem_Icc.mp hj; exact mem_range.mpr (by omega)
      · intro a ha b hb h
        obtain ⟨_, ha2⟩ := mem_Icc.mp ha; obtain ⟨_, hb2⟩ := mem_Icc.mp hb
        dsimp only at h; omega
      · intro r hr; have hr' := mem_range.mp hr
        exact ⟨n - r, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro j hj; obtain ⟨h1', h2'⟩ := mem_Icc.mp hj
        rw [show n - k - (n - j) = j - k by omega]
    rw [hL, hR, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _; ring

private theorem hasLogDeriv_finset_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries R) (L : ι → ℕ → R)
    (h : ∀ i ∈ s, HasLogDeriv (f i) (L i)) :
    HasLogDeriv (∏ i ∈ s, f i) (fun k => ∑ i ∈ s, L i k) := by
  induction s using Finset.induction with
  | empty => simpa using hasLogDeriv_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := hasLogDeriv_mul (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using h1

private noncomputable def linFactor {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  1 + PowerSeries.C a * PowerSeries.X

private theorem coeff_linFactor {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (linFactor a) = if n = 0 then 1 else if n = 1 then a else 0 := by
  unfold linFactor
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp_all

private noncomputable def invLinFactor {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => (-a) ^ n

private theorem linFactor_mul_invLinFactor {R : Type*} [CommRing R] (a : R) :
    linFactor a * invLinFactor a = 1 := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (linFactor a) * PowerSeries.coeff j (invLinFactor a))]
  cases n with
  | zero =>
    simp [coeff_linFactor, invLinFactor]
  | succ n =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    rw [sum_range_succ', sum_range_succ']
    have hzero : ∀ k ∈ range n,
        PowerSeries.coeff (k + 1 + 1) (linFactor a) *
          PowerSeries.coeff (n + 1 - (k + 1 + 1)) (invLinFactor a) = 0 := by
      intro k _
      simp [coeff_linFactor]
    rw [sum_eq_zero hzero, zero_add]
    simp [coeff_linFactor, invLinFactor, pow_succ']

private theorem hasLogDeriv_linFactor {R : Type*} [CommRing R] (a : R) :
    HasLogDeriv (linFactor a) (fun k => (-1 : R) ^ (k + 1) * a ^ k) := by
  refine ⟨by simp [coeff_linFactor], fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      simp [coeff_linFactor]
    | succ n =>
      have hlhs : PowerSeries.coeff (n + 2) (linFactor a) = 0 := by
        simp [coeff_linFactor]
      rw [hlhs, mul_zero]
      have hsplit : Icc 1 (n + 2) = insert (n + 2) (insert (n + 1) (Icc 1 n)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      have hrest : ∑ k ∈ Icc 1 n, (-1 : R) ^ (k + 1) * a ^ k *
          PowerSeries.coeff (n + 2 - k) (linFactor a) = 0 := by
        apply sum_eq_zero
        intro k hk
        obtain ⟨_, hk2⟩ := mem_Icc.mp hk
        obtain ⟨m, hm⟩ : ∃ m, n + 2 - k = m + 2 := ⟨n - k, by omega⟩
        rw [hm]
        simp [coeff_linFactor]
      rw [hrest, add_zero, Nat.sub_self, show n + 2 - (n + 1) = 1 by omega]
      simp only [coeff_linFactor, if_true, show (1 : ℕ) ≠ 0 by decide, if_false, mul_one]
      rw [show n + 2 + 1 = (n + 1 + 1) + 1 by omega, pow_succ (-1 : R), pow_succ a (n + 1)]
      ring

private theorem hasLogDeriv_invLinFactor {R : Type*} [CommRing R] (a : R) :
    HasLogDeriv (invLinFactor a) (fun k => (-1 : R) ^ k * a ^ k) := by
  refine ⟨by simp [invLinFactor], fun n hn => ?_⟩
  simp only [invLinFactor, PowerSeries.coeff_mk]
  have hterm : ∀ k ∈ Icc 1 n, (-1 : R) ^ k * a ^ k * (-a) ^ (n - k) = (-a) ^ n := by
    intro k hk
    have hk_le : k ≤ n := (mem_Icc.mp hk).2
    rw [show (-1 : R) ^ k * a ^ k = (-a) ^ k by rw [← mul_pow]; ring]
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [sum_congr rfl hterm, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private noncomputable def parityFactor {R : Type*} [CommRing R] (a : R) (j : ℕ) : PowerSeries R :=
  if j % 2 = 1 then linFactor a else invLinFactor a

private theorem parityFactor_mul_succ {R : Type*} [CommRing R] (a : R) (j : ℕ) :
    parityFactor a j * parityFactor a (j + 1) = 1 := by
  unfold parityFactor
  by_cases h : j % 2 = 1
  · rw [if_pos h, if_neg (by omega)]
    exact linFactor_mul_invLinFactor a
  · rw [if_neg h, if_pos (by omega), mul_comm]
    exact linFactor_mul_invLinFactor a

private theorem hasLogDeriv_parityFactor {R : Type*} [CommRing R] (a : R) (j : ℕ) :
    HasLogDeriv (parityFactor a j) (fun k => (-1 : R) ^ k * (-1 : R) ^ j * a ^ k) := by
  unfold parityFactor
  by_cases h : j % 2 = 1
  · rw [if_pos h]
    have hodd : Odd j := Nat.odd_iff.mpr h
    have h1 := hasLogDeriv_linFactor a
    refine ⟨h1.1, fun n hn => ?_⟩
    rw [h1.2 n hn]
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [hodd.neg_one_pow, pow_succ]
  · rw [if_neg h]
    have hev : Even j := Nat.even_iff.mpr (by omega)
    have h1 := hasLogDeriv_invLinFactor a
    refine ⟨h1.1, fun n hn => ?_⟩
    rw [h1.2 n hn]
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [hev.neg_one_pow]
    ring

private theorem map_parityFactor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : R) (j : ℕ) :
    PowerSeries.map φ (parityFactor a j) = parityFactor (φ a) j := by
  unfold parityFactor
  split_ifs
  · ext n
    simp only [PowerSeries.coeff_map, coeff_linFactor]
    split_ifs <;> simp
  · ext n
    simp [invLinFactor, PowerSeries.coeff_map]

private noncomputable def approxSeries (M : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ range M, parityFactor (((2 * j + 1 : ℕ) : ℤ) ^ 2) j

private theorem hasLogDeriv_approxSeries (M : ℕ) :
    HasLogDeriv (approxSeries M) (halfLogDeriv M) := by
  have h1 := hasLogDeriv_finset_prod (range M)
    (fun j => parityFactor (((2 * j + 1 : ℕ) : ℤ) ^ 2) j)
    (fun j k => (-1 : ℤ) ^ k * (-1 : ℤ) ^ j * (((2 * j + 1 : ℕ) : ℤ) ^ 2) ^ k)
    (fun j _ => hasLogDeriv_parityFactor _ j)
  unfold approxSeries
  refine ⟨h1.1, fun n hn => ?_⟩
  rw [h1.2 n hn]
  apply sum_congr rfl
  intro k _
  congr 1
  unfold halfLogDeriv
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← pow_mul]
  ring

/-! ### Part 3: `2^m * m! * (c m - f_r(m))` is an integer divisible by `p^r` -/

private theorem diff_scaled_int_dvd (E c : ℕ → ℚ) (e : ℕ → ℤ)
    (he_eq : ∀ k, E k = (e k : ℚ)) (he0 : e 0 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℤ) * e k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Icc 1 n, (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
    {M_ord : ℕ} (hM_odd : Odd M_ord) (m : ℕ) :
    ∃ Z : ℤ, (2 : ℚ) ^ m * (m.factorial : ℚ) *
      (c m - ((PowerSeries.coeff m (approxSeries (M_ord / 2)) : ℤ) : ℚ)) = (M_ord : ℚ) * (Z : ℚ) := by
  have hF := hasLogDeriv_approxSeries (M_ord / 2)
  let f : ℕ → ℤ := fun k => PowerSeries.coeff k (approxSeries (M_ord / 2))
  change ∃ Z : ℤ, (2 : ℚ) ^ m * (m.factorial : ℚ) * (c m - (f m : ℚ)) = (M_ord : ℚ) * (Z : ℚ)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      have hf0 : f 0 = 1 := hF.1
      rw [hc0, hf0]
      simp
    | succ m =>
      have hc_rec := hc (m + 1) (Nat.succ_pos m)
      have hf_rec : ((m + 1 : ℕ) : ℚ) * (f (m + 1) : ℚ) =
          ∑ k ∈ Icc 1 (m + 1),
            (halfLogDeriv (M_ord / 2) k : ℚ) * (f (m + 1 - k) : ℚ) := by
        exact_mod_cast hF.2 (m + 1) (Nat.succ_pos m)
      have hterm_c : ∀ k ∈ Icc 1 (m + 1),
          (k : ℚ) * ((-1 : ℚ) ^ k * E k / (2 * k : ℚ)) * c (m + 1 - k) =
          ((-1 : ℚ) ^ k * (e k : ℚ) / 2) * c (m + 1 - k) := by
        intro k hk
        have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : k ≠ 0)
        rw [he_eq k]
        field_simp [hk0]
      rw [sum_congr rfl hterm_c] at hc_rec
      have hsub : ((m + 1 : ℕ) : ℚ) * (c (m + 1) - (f (m + 1) : ℚ)) =
          ∑ k ∈ Icc 1 (m + 1),
            (((-1 : ℚ) ^ k * (e k : ℚ) / 2) * (c (m + 1 - k) - (f (m + 1 - k) : ℚ)) +
            (((-1 : ℚ) ^ k * (e k : ℚ) - 2 * (halfLogDeriv (M_ord / 2) k : ℚ)) / 2) *
              (f (m + 1 - k) : ℚ)) := by
        rw [mul_sub, hc_rec, hf_rec, ← sum_sub_distrib]
        apply sum_congr rfl
        intro k _
        ring
      have hfac_eq : (2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) =
          (2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) * ((m + 1 : ℕ) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hstep : (2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) *
          (c (m + 1) - (f (m + 1) : ℚ)) =
          ∑ k ∈ Icc 1 (m + 1),
            ((2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) *
              (((-1 : ℚ) ^ k * (e k : ℚ) / 2) * (c (m + 1 - k) - (f (m + 1 - k) : ℚ))) +
            (2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) *
              ((((-1 : ℚ) ^ k * (e k : ℚ) - 2 * (halfLogDeriv (M_ord / 2) k : ℚ)) / 2) *
                (f (m + 1 - k) : ℚ))) := by
        rw [hfac_eq, mul_assoc, hsub, Finset.mul_sum]
        apply sum_congr rfl; intro k _; ring
      -- Show each summand is an integer multiple of M_ord
      have hpiece : ∀ k ∈ Icc 1 (m + 1), ∃ W : ℤ,
          (2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) *
            (((-1 : ℚ) ^ k * (e k : ℚ) / 2) * (c (m + 1 - k) - (f (m + 1 - k) : ℚ))) +
          (2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) *
            ((((-1 : ℚ) ^ k * (e k : ℚ) - 2 * (halfLogDeriv (M_ord / 2) k : ℚ)) / 2) *
              (f (m + 1 - k) : ℚ)) =
          (M_ord : ℚ) * (W : ℚ) := by
        intro k hk
        obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
        have hlt : m + 1 - k < m + 1 := by omega
        obtain ⟨Z_prev, hZ_prev⟩ := ih (m + 1 - k) hlt
        obtain ⟨Q_k, hQ_k⟩ := euler_congr_two_halfLogDeriv e he0 he hM_odd hk1
        obtain ⟨fac_q, hfac_q⟩ := Nat.factorial_dvd_factorial (show m + 1 - k ≤ m by omega)
        have h1_part : (2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) *
            (((-1 : ℚ) ^ k * (e k : ℚ) / 2) * (c (m + 1 - k) - (f (m + 1 - k) : ℚ))) =
            (M_ord : ℚ) * (((2 : ℤ) ^ (k - 1) * (fac_q : ℤ) * (-1 : ℤ) ^ k * e k * Z_prev : ℤ) : ℚ) := by
          have hpow2 : (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (m + 1 - k) := by
            rw [← pow_succ', ← pow_add]
            congr 1; omega
          have hfq : (m.factorial : ℚ) = ((m + 1 - k).factorial : ℚ) * (fac_q : ℚ) := by
            exact_mod_cast hfac_q
          rw [hpow2, hfq]
          have hrearr : 2 * (2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (m + 1 - k) *
              (((m + 1 - k).factorial : ℚ) * (fac_q : ℚ)) *
              (((-1 : ℚ) ^ k * (e k : ℚ) / 2) * (c (m + 1 - k) - (f (m + 1 - k) : ℚ))) =
              ((2 : ℚ) ^ (k - 1) * (fac_q : ℚ) * (-1 : ℚ) ^ k * (e k : ℚ)) *
              ((2 : ℚ) ^ (m + 1 - k) * ((m + 1 - k).factorial : ℚ) *
                (c (m + 1 - k) - (f (m + 1 - k) : ℚ))) := by
            ring
          rw [hrearr, hZ_prev]
          push_cast; ring
        have h2_part : (2 : ℚ) ^ (m + 1) * (m.factorial : ℚ) *
            ((((-1 : ℚ) ^ k * (e k : ℚ) - 2 * (halfLogDeriv (M_ord / 2) k : ℚ)) / 2) *
              (f (m + 1 - k) : ℚ)) =
            (M_ord : ℚ) * (((2 : ℤ) ^ m * (m.factorial : ℤ) * Q_k * f (m + 1 - k) : ℤ) : ℚ) := by
          have hQ_cast : (-1 : ℚ) ^ k * (e k : ℚ) - 2 * (halfLogDeriv (M_ord / 2) k : ℚ) =
              (M_ord : ℚ) * (Q_k : ℚ) := by exact_mod_cast hQ_k
          rw [hQ_cast, pow_succ']
          push_cast; ring
        refine ⟨(2 : ℤ) ^ (k - 1) * (fac_q : ℤ) * (-1 : ℤ) ^ k * e k * Z_prev +
          (2 : ℤ) ^ m * (m.factorial : ℤ) * Q_k * f (m + 1 - k), ?_⟩
        rw [h1_part, h2_part]
        push_cast; ring
      choose W hW using hpiece
      refine ⟨∑ k ∈ Icc 1 (m + 1), if h : k ∈ Icc 1 (m + 1) then W k h else 0, ?_⟩
      rw [hstep, Int.cast_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [dif_pos hk]
      exact hW k hk

/-! ### Part 4: Reduction of `approxSeries` modulo `p` and half-period block cancellation -/

private noncomputable def halfSeries (p : ℕ) : PowerSeries (ZMod p) :=
  ∏ j ∈ range ((p - 1) / 2), parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) j

private noncomputable def invHalfSeries (p : ℕ) : PowerSeries (ZMod p) :=
  ∏ j ∈ range ((p - 1) / 2), parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) (j + 1)

private theorem halfSeries_mul_invHalfSeries (p : ℕ) :
    halfSeries p * invHalfSeries p = 1 := by
  unfold halfSeries invHalfSeries
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  exact parityFactor_mul_succ _ j

private theorem parityFactor_period {p : ℕ} (hp : Odd p) (m a : ℕ) :
    parityFactor (((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m * p + a) =
      if m % 2 = 0 then parityFactor (((2 * a + 1 : ℕ) : ZMod p) ^ 2) a
      else parityFactor (((2 * a + 1 : ℕ) : ZMod p) ^ 2) (a + 1) := by
  have hval : ((2 * (m * p + a) + 1 : ℕ) : ZMod p) = ((2 * a + 1 : ℕ) : ZMod p) := by
    push_cast
    simp
  rw [hval]
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hp
  have hpar : (m * p + a) % 2 = (m + a) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hp_mod, mul_one, Nat.mod_mod, ← Nat.add_mod]
  unfold parityFactor
  split_ifs <;> (try rfl) <;> omega

private theorem fullBlock_prod {p : ℕ} (hp : Odd p) (m : ℕ) :
    (∏ a ∈ range p, parityFactor (((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m * p + a)) =
      if m % 2 = 0 then halfSeries p ^ 2 else invHalfSeries p ^ 2 := by
  let t := (p - 1) / 2
  have hp_eq : p = 2 * t + 1 := by obtain ⟨q, rfl⟩ := hp; dsimp [t]; omega
  have hsplit : range p = range t ∪ ({t} ∪ Ico (t + 1) (2 * t + 1)) := by
    ext a; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
  have hd1 : Disjoint (range t) ({t} ∪ Ico (t + 1) (2 * t + 1)) := by
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_range, mem_union, mem_singleton, mem_Ico] at h1 h2; omega
  have hd2 : Disjoint ({t} : Finset ℕ) (Ico (t + 1) (2 * t + 1)) := by
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_singleton, mem_Ico] at h1 h2; omega
  rw [hsplit, prod_union hd1, prod_union hd2, prod_singleton]
  have hmid : parityFactor (((2 * (m * p + t) + 1 : ℕ) : ZMod p) ^ 2) (m * p + t) = 1 := by
    have hz : ((2 * (m * p + t) + 1 : ℕ) : ZMod p) = 0 := by
      have hdiv : p ∣ 2 * (m * p + t) + 1 := ⟨2 * m + 1, by rw [hp_eq]; ring⟩
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
    unfold parityFactor
    split_ifs
    · simp [linFactor]
    · ext n; cases n <;> simp [invLinFactor, PowerSeries.coeff_one]
  rw [hmid, one_mul]
  have htail : ∏ a ∈ Ico (t + 1) (2 * t + 1),
        parityFactor (((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m * p + a) =
      ∏ a ∈ range t,
        parityFactor (((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m * p + a) := by
    symm
    refine Finset.prod_nbij (fun a => 2 * t - a) ?_ ?_ ?_ ?_
    · intro a ha; have := mem_range.mp ha; exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      have := mem_range.mp ha; have := mem_range.mp hb; dsimp only at h; omega
    · intro a ha; obtain ⟨h1, h2⟩ := mem_Ico.mp ha
      exact ⟨2 * t - a, mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro a ha
      have hat : a < t := mem_range.mp ha
      have hsq : ((2 * (m * p + (2 * t - a)) + 1 : ℕ) : ZMod p) ^ 2 =
          ((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2 := by
        have hsum : (2 * (m * p + (2 * t - a)) + 1) + (2 * (m * p + a) + 1) = (4 * m + 2) * p := by
          have hsub : (2 * t - a) + a = 2 * t := by omega
          calc
            (2 * (m * p + (2 * t - a)) + 1) + (2 * (m * p + a) + 1) =
                4 * m * p + 2 * ((2 * t - a) + a) + 2 := by ring
            _ = 4 * m * p + 2 * (2 * t + 1) := by rw [hsub]; ring
            _ = (4 * m + 2) * p := by rw [← hp_eq]; ring
        have hcast : ((2 * (m * p + (2 * t - a)) + 1 : ℕ) : ZMod p) +
            ((2 * (m * p + a) + 1 : ℕ) : ZMod p) = 0 := by
          have := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left p (4 * m + 2))
          rw [← hsum, Nat.cast_add] at this
          exact this
        have hneg : ((2 * (m * p + (2 * t - a)) + 1 : ℕ) : ZMod p) =
            -((2 * (m * p + a) + 1 : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hcast
        rw [hneg, neg_sq]
      rw [hsq]
      unfold parityFactor
      have hpar : (m * p + (2 * t - a)) % 2 = (m * p + a) % 2 := by omega
      rw [hpar]
  rw [htail, ← sq]
  have hfirst : ∏ a ∈ range t,
        parityFactor (((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m * p + a) =
      if m % 2 = 0 then halfSeries p else invHalfSeries p := by
    by_cases hm : m % 2 = 0
    · rw [if_pos hm]
      unfold halfSeries
      apply prod_congr rfl
      intro a _
      rw [parityFactor_period hp m a, if_pos hm]
    · rw [if_neg hm]
      unfold invHalfSeries
      apply prod_congr rfl
      intro a _
      rw [parityFactor_period hp m a, if_neg hm]
  rw [hfirst]
  split_ifs <;> rfl

private theorem approxSeries_map_eq_halfSeries {p r : ℕ} (hp : Odd p) (hr : 1 ≤ r) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (approxSeries (p ^ r / 2)) = halfSeries p := by
  let t := (p - 1) / 2
  have hp_eq : p = 2 * t + 1 := by obtain ⟨q, rfl⟩ := hp; dsimp [t]; omega
  have hpr_odd : Odd (p ^ r) := hp.pow
  have hpr1_odd : Odd (p ^ (r - 1)) := hp.pow
  let m0 := p ^ (r - 1) / 2
  have hpr1_eq : p ^ (r - 1) = 2 * m0 + 1 := by obtain ⟨q, hq⟩ := hpr1_odd; dsimp [m0]; omega
  have hM_eq : p ^ r / 2 = m0 * p + t := by
    have hmul : p ^ r = p ^ (r - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    have h2 : p ^ r = 2 * (m0 * p + t) + 1 := by
      calc
        p ^ r = (2 * m0 + 1) * p := by rw [hmul, hpr1_eq]
        _ = 2 * m0 * p + p := by ring
        _ = 2 * (m0 * p + t) + 1 := by rw [hp_eq]; ring
    omega
  unfold approxSeries
  rw [map_prod]
  simp_rw [map_parityFactor, map_pow, map_natCast]
  rw [hM_eq]
  have hsplit : range (m0 * p + t) = range (m0 * p) ∪ Ico (m0 * p) (m0 * p + t) := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range (m0 * p)) (Ico (m0 * p) (m0 * p + t)) := by
    rw [disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  rw [hsplit, prod_union hdisj]
  have htail : ∏ j ∈ Ico (m0 * p) (m0 * p + t),
        parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) j =
      if m0 % 2 = 0 then halfSeries p else invHalfSeries p := by
    have hshift : ∏ j ∈ Ico (m0 * p) (m0 * p + t),
          parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) j =
        ∏ a ∈ range t,
          parityFactor (((2 * (m0 * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m0 * p + a) := by
      symm
      refine Finset.prod_nbij (fun a => m0 * p + a) ?_ ?_ ?_ ?_
      · intro a ha; have := mem_range.mp ha; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; dsimp only at h; omega
      · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj
        exact ⟨j - m0 * p, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro a _; rfl
    rw [hshift]
    by_cases hm : m0 % 2 = 0
    · rw [if_pos hm]
      unfold halfSeries
      apply prod_congr rfl
      intro a _
      rw [parityFactor_period hp m0 a, if_pos hm]
    · rw [if_neg hm]
      unfold invHalfSeries
      apply prod_congr rfl
      intro a _
      rw [parityFactor_period hp m0 a, if_neg hm]
  have hblocks : ∀ m : ℕ, ∏ j ∈ range (m * p),
        parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) j =
      if m % 2 = 0 then 1 else halfSeries p ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsp : range ((m + 1) * p) = range (m * p) ∪ Ico (m * p) (m * p + p) := by
        ext j; simp only [mem_range, mem_union, mem_Ico, Nat.add_mul, one_mul]; omega
      have hdj : Disjoint (range (m * p)) (Ico (m * p) (m * p + p)) := by
        rw [disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
      rw [hsp, prod_union hdj, ih]
      have hblk : ∏ j ∈ Ico (m * p) (m * p + p),
            parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) j =
          ∏ a ∈ range p,
            parityFactor (((2 * (m * p + a) + 1 : ℕ) : ZMod p) ^ 2) (m * p + a) := by
        symm
        refine Finset.prod_nbij (fun a => m * p + a) ?_ ?_ ?_ ?_
        · intro a ha; have := mem_range.mp ha; exact mem_Ico.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; dsimp only at h; omega
        · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj
          exact ⟨j - m * p, mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro a _; rfl
      rw [hblk, fullBlock_prod hp m]
      by_cases hm : m % 2 = 0
      · rw [if_pos hm, if_pos hm, if_neg (by omega), one_mul]
      · rw [if_neg hm, if_neg hm, if_pos (by omega), ← mul_pow, halfSeries_mul_invHalfSeries, one_pow]
  rw [hblocks m0, htail]
  by_cases hm : m0 % 2 = 0
  · rw [if_pos hm, if_pos hm, one_mul]
  · rw [if_neg hm, if_neg hm, sq, mul_assoc, halfSeries_mul_invHalfSeries, mul_one]

/-! ### Part 5: Finite-field polynomial identity and coefficient extraction for `halfSeries p` -/

private theorem prod_linFactor_eq_one_sub {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    let t := (p - 1) / 2
    ∏ j ∈ range t, (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) =
      1 - Polynomial.C ((-1 : ZMod p) ^ t) * Polynomial.X ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  intro t
  have hp_eq : p = 2 * t + 1 := by obtain ⟨q, rfl⟩ := hodd; dsimp [t]; omega
  let LHS : Polynomial (ZMod p) :=
    ∏ j ∈ range t, (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X)
  let RHS : Polynomial (ZMod p) := 1 - Polynomial.C ((-1 : ZMod p) ^ t) * Polynomial.X ^ t
  change LHS = RHS
  have hdeg_L : LHS.natDegree ≤ t := by
    calc
      LHS.natDegree ≤ ∑ j ∈ range t,
          (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ range t, 1 := by
        apply Finset.sum_le_sum
        intro j _
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])
      _ = t := by simp
  have hdeg_R : RHS.natDegree ≤ t := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
  have hdeg_diff : (LHS - RHS).natDegree ≤ t :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_L hdeg_R)
  have hnz : ∀ j ∈ range t, ((2 * j + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro j hj hz
    have hjlt := mem_range.mp hj
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have := Nat.le_of_dvd (by omega : 0 < 2 * j + 1) hd
    omega
  let pts : Finset (ZMod p) :=
    insert 0 ((range t).image (fun j => -((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)))
  have hinj : Set.InjOn (fun j : ℕ => -((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) (range t) := by
    intro i hi j hj heq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hsq : ((2 * i + 1 : ℕ) : ZMod p) ^ 2 = ((2 * j + 1 : ℕ) : ZMod p) ^ 2 := by
      have h1 : (((2 * i + 1 : ℕ) : ZMod p) ^ 2)⁻¹ = (((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹ :=
        neg_inj.mp heq
      exact inv_inj.mp h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have hmod := (ZMod.natCast_eq_natCast_iff (2 * i + 1) (2 * j + 1) p).mp hpos
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have hsum0 : ((2 * i + 1 + (2 * j + 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, hneg, neg_add_cancel]
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
      have h2 : p ∣ 2 * (i + j + 1) := by simpa [show 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) by omega] using hd
      have hcop : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (by
        intro h; have := Nat.le_of_dvd (by decide) h; omega)
      have hdiv : p ∣ i + j + 1 := hcop.dvd_of_dvd_mul_left h2
      have hle := Nat.le_of_dvd (by omega : 0 < i + j + 1) hdiv
      omega
  have hzero_not_mem : (0 : ZMod p) ∉ (range t).image (fun j => -((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
    have hne := hnz j hj
    have hinv : ((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero 2 hne)
    exact hinv (neg_eq_zero.mp heq)
  have hcard : pts.card = t + 1 := by
    dsimp [pts]
    rw [card_insert_of_notMem hzero_not_mem, card_image_of_injOn hinj, card_range]
  have hroots : ∀ x ∈ pts, (LHS - RHS).IsRoot x := by
    intro x hx
    rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    rcases mem_insert.mp hx with rfl | hmem
    · simp only [LHS, RHS, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      have htpos : t ≠ 0 := by have := hp.two_le; omega
      simp [zero_pow htpos]
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
      have hne := hnz j hj
      have hL0 : LHS.eval (-((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) = 0 := by
        dsimp [LHS]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hj ?_
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 hne), add_neg_cancel]
      have hR0 : RHS.eval (-((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) = 0 := by
        dsimp [RHS]
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hpow : (-1 : ZMod p) ^ t * (-((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹)) ^ t =
            ((((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹) ^ t := by
          rw [← mul_pow]; congr 1; ring
        rw [hpow, inv_pow, ← pow_mul, show 2 * t = p - 1 by omega,
          ZMod.pow_card_sub_one_eq_one hne, inv_one, sub_self]
      rw [hL0, hR0]
  by_contra hne_poly
  have hsub_ne : LHS - RHS ≠ 0 := sub_ne_zero.mpr hne_poly
  have hle_roots : pts.card ≤ (LHS - RHS).roots.card := by
    have hsub : pts.val ⊆ (LHS - RHS).roots := by
      intro x hx
      exact (Polynomial.mem_roots hsub_ne).mpr (hroots x hx)
    have hnodup : pts.val.Nodup := pts.nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
  have hbound := Polynomial.card_roots' (LHS - RHS)
  omega

private theorem halfSeries_coeff {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) :
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (range t).filter (fun j => j % 2 = 1),
        (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
    PowerSeries.coeff n (halfSeries p) =
      ∑ i ∈ range (n / t + 1), ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t) := by
  intro t Q
  have ht_pos : 0 < t := by have := hp.two_le; obtain ⟨q, hq⟩ := hodd; dsimp [t]; omega
  let D_poly : Polynomial (ZMod p) :=
    ∏ j ∈ range t, (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X)
  have hD_eq : D_poly = 1 - Polynomial.C ((-1 : ZMod p) ^ t) * Polynomial.X ^ t :=
    prod_linFactor_eq_one_sub hp hodd
  have htoPS_lin (a : ZMod p) :
      ((1 + Polynomial.C a * Polynomial.X : Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
        linFactor a := by
    simp [linFactor, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hcoe_prod : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
      ((∏ j ∈ s, f j : Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
        ∏ j ∈ s, (f j : PowerSeries (ZMod p)) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [prod_insert ha, ih]
  have hprod_eq : halfSeries p * (D_poly : PowerSeries (ZMod p)) = (Q : PowerSeries (ZMod p)) := by
    unfold halfSeries
    dsimp [D_poly, Q]
    rw [hcoe_prod, ← Finset.prod_mul_distrib]
    have hterm : ∀ j ∈ range t,
        parityFactor (((2 * j + 1 : ℕ) : ZMod p) ^ 2) j *
          ((1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X :
              Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
        if j % 2 = 1 then
          (((1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2 :
              Polynomial (ZMod p)) : PowerSeries (ZMod p))
        else 1 := by
      intro j _
      rw [htoPS_lin]
      unfold parityFactor
      split_ifs
      · rw [Polynomial.coe_pow, htoPS_lin, ← sq]
      · rw [mul_comm, linFactor_mul_invLinFactor]
    rw [prod_congr rfl hterm, ← prod_filter, hcoe_prod]
  let geom : PowerSeries (ZMod p) :=
    PowerSeries.mk fun k => if t ∣ k then ((-1 : ZMod p) ^ t) ^ (k / t) else 0
  have hgeom_inv : (D_poly : PowerSeries (ZMod p)) * geom = 1 := by
    rw [hD_eq]
    have hD_ps : ((1 - Polynomial.C ((-1 : ZMod p) ^ t) * Polynomial.X ^ t :
        Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
        1 - PowerSeries.C ((-1 : ZMod p) ^ t) * PowerSeries.X ^ t := by
      simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    rw [hD_ps, sub_mul, one_mul]
    ext k
    rw [map_sub, PowerSeries.coeff_one]
    have hshift : PowerSeries.coeff k (PowerSeries.C ((-1 : ZMod p) ^ t) * PowerSeries.X ^ t * geom) =
        if t ≤ k then (-1 : ZMod p) ^ t * PowerSeries.coeff (k - t) geom else 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    rw [hshift]
    dsimp [geom]
    simp only [PowerSeries.coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_pos (dvd_zero t), if_neg (by omega : ¬ t ≤ 0)]
      simp
    · rw [if_neg hk0]
      by_cases hle : t ≤ k
      · rw [if_pos hle]
        have hdvd_iff : t ∣ k ↔ t ∣ k - t := by
          constructor
          · rintro ⟨q, hq⟩
            cases q with
            | zero => simp at hq; omega
            | succ q' => refine ⟨q', ?_⟩; rw [hq, Nat.mul_succ]; omega
          · rintro ⟨q, hq⟩
            refine ⟨q + 1, ?_⟩
            rw [Nat.mul_succ]; omega
        by_cases htk : t ∣ k
        · rw [if_pos htk, if_pos (hdvd_iff.mp htk)]
          have hdiv : k / t = (k - t) / t + 1 := by
            obtain ⟨q, hq⟩ := htk
            have hq1 : 1 ≤ q := by cases q <;> omega
            rw [hq, show t * q - t = t * (q - 1) by rw [Nat.mul_sub, mul_one]]
            rw [Nat.mul_div_cancel_left _ ht_pos, Nat.mul_div_cancel_left _ ht_pos]
            omega
          rw [hdiv, pow_succ', sub_self]
        · rw [if_neg htk, if_neg (fun h => htk (hdvd_iff.mpr h)), mul_zero, sub_zero]
      · rw [if_neg hle, if_neg (fun hd => hle (Nat.le_of_dvd (by omega) hd)), sub_self]
  have hF_eq : halfSeries p = (Q : PowerSeries (ZMod p)) * geom := by
    calc
      halfSeries p = halfSeries p * ((D_poly : PowerSeries (ZMod p)) * geom) := by
        rw [hgeom_inv, mul_one]
      _ = (halfSeries p * (D_poly : PowerSeries (ZMod p))) * geom := (mul_assoc _ _ _).symm
      _ = (Q : PowerSeries (ZMod p)) * geom := by rw [hprod_eq]
  rw [hF_eq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (Q : PowerSeries (ZMod p)) * PowerSeries.coeff j geom)]
  have href := Finset.sum_range_reflect
    (fun k => PowerSeries.coeff (n - k) (Q : PowerSeries (ZMod p)) * PowerSeries.coeff k geom) (n + 1)
  have hsym : ∑ k ∈ range (n + 1),
        PowerSeries.coeff k (Q : PowerSeries (ZMod p)) * PowerSeries.coeff (n - k) geom =
      ∑ k ∈ range (n + 1),
        PowerSeries.coeff (n - k) (Q : PowerSeries (ZMod p)) * PowerSeries.coeff k geom := by
    rw [← href]
    apply sum_congr rfl
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rw [hsym]
  simp only [geom, PowerSeries.coeff_mk, Polynomial.coeff_coe, mul_ite, mul_zero]
  rw [← sum_filter]
  symm
  refine Finset.sum_nbij (fun i => i * t) ?_ ?_ ?_ ?_
  · intro i hi
    have hle : i ≤ n / t := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hmul : i * t ≤ n := (Nat.mul_le_mul_right t hle).trans (Nat.div_mul_le_self n t)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_left t i⟩
  · intro a _ b _ h; dsimp only at h; exact Nat.eq_of_mul_eq_mul_right ht_pos h
  · intro k hk
    obtain ⟨hr, hdvd⟩ := mem_filter.mp hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    obtain ⟨i, rfl⟩ := hdvd
    have hi_le : i ≤ n / t := (Nat.le_div_iff_mul_le ht_pos).mpr (by rwa [mul_comm])
    exact ⟨i, mem_range.mpr (by omega), by dsimp only; ring⟩
  · intro i _
    rw [Nat.mul_div_cancel _ ht_pos, mul_comm]

end OMA.P_oeis_a280443_R1_H1

theorem OMA.solution : OMA.R_oeis_a280443_R1.H1 := by
  intro E c hE0 hE hc0 hc p n hp hodd hn
  obtain ⟨e, he_eq, he0, he⟩ := OMA.P_oeis_a280443_R1_H1.euler_int E hE0 hE
  let exp := n.factorial.factorization p
  let r := exp + 1
  have hr : 1 ≤ r := Nat.succ_pos exp
  have hpr_odd : Odd (p ^ r) := hodd.pow
  obtain ⟨Z, hZ⟩ := OMA.P_oeis_a280443_R1_H1.diff_scaled_int_dvd E c e he_eq he0 he hc0 hc hpr_odd n
  -- Factor n! = p^exp * u with ¬ p ∣ u
  have hpe_dvd : p ^ exp ∣ n.factorial := Nat.ordProj_dvd n.factorial p
  obtain ⟨u, hu_eq⟩ := hpe_dvd
  have hpu : ¬ p ∣ u := by
    intro hdiv
    apply Nat.pow_succ_factorization_not_dvd (Nat.factorial_ne_zero n) hp
    obtain ⟨v, rfl⟩ := hdiv
    refine ⟨v, ?_⟩
    change n.factorial = p ^ (exp + 1) * v
    rw [hu_eq, pow_succ]
    ring
  -- Cancel p^exp from 2^n * (p^exp * u) * (c n - f_r(n)) = p^(exp + 1) * Z
  let f_val : ℤ := PowerSeries.coeff n (OMA.P_oeis_a280443_R1_H1.approxSeries (p ^ r / 2))
  have hcancel : (2 : ℚ) ^ n * (u : ℚ) * (c n - (f_val : ℚ)) = (p : ℚ) * (Z : ℚ) := by
    have hp_ne : ((p : ℚ) ^ exp) ≠ 0 := pow_ne_zero exp (by exact_mod_cast hp.ne_zero)
    apply mul_left_cancel₀ hp_ne
    have h1 : (p : ℚ) ^ exp * ((2 : ℚ) ^ n * (u : ℚ) * (c n - (f_val : ℚ))) =
        (2 : ℚ) ^ n * (n.factorial : ℚ) * (c n - (f_val : ℚ)) := by
      have hfac : (n.factorial : ℚ) = (p : ℚ) ^ exp * (u : ℚ) := by exact_mod_cast hu_eq
      rw [hfac]; ring
    rw [h1, hZ]
    dsimp [r]
    rw [pow_succ']
    push_cast; ring
  -- Clear denominator of c n
  have hden_pos : (0 : ℚ) < ((c n).den : ℚ) := by exact_mod_cast (c n).den_pos
  have hrat_eq : c n = ((c n).num : ℚ) / ((c n).den : ℚ) := (Rat.num_div_den (c n)).symm
  have hint_eq : (2 : ℤ) ^ n * (u : ℤ) * ((c n).num - f_val * ((c n).den : ℤ)) =
      (p : ℤ) * Z * ((c n).den : ℤ) := by
    have hq : (((2 : ℤ) ^ n * (u : ℤ) * ((c n).num - f_val * ((c n).den : ℤ)) : ℤ) : ℚ) =
        (((p : ℤ) * Z * ((c n).den : ℤ) : ℤ) : ℚ) := by
      have hmul := congrArg (fun x : ℚ => x * ((c n).den : ℚ)) hcancel
      rw [hrat_eq] at hmul
      have hne : ((c n).den : ℚ) ≠ 0 := hden_pos.ne'
      push_cast
      field_simp [hne] at hmul
      linarith
    exact_mod_cast hq
  -- Prove ¬ p ∣ (c n).den and reduce mod p
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    have hp2' := hp.two_le
    obtain ⟨q, hq⟩ := hodd
    omega
  have h2u_ne : (2 : ZMod p) ^ n * (u : ZMod p) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero n (by
        intro hz
        exact hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)))
    · intro hz
      exact hpu ((ZMod.natCast_eq_zero_iff u p).mp hz)
  have hden_ne : (((c n).den : ℤ) : ZMod p) ≠ 0 := by
    intro hden0
    have hp_den : p ∣ (c n).den := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hden0)
    have hmod := congrArg (fun x : ℤ => (x : ZMod p)) hint_eq
    push_cast at hmod
    rw [show (((c n).den : ℕ) : ZMod p) = 0 from by simpa using hden0] at hmod
    simp only [mul_zero, sub_zero] at hmod
    have hnum0 : ((c n).num : ZMod p) = 0 := (mul_eq_zero.mp hmod).resolve_left h2u_ne
    have hp_num : (p : ℤ) ∣ (c n).num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum0
    have hp_nat : p ∣ (c n).num.natAbs := Int.natCast_dvd.mp hp_num
    have hcop := (c n).reduced
    exact hp.not_dvd_one (Nat.dvd_gcd hp_nat hp_den |>.trans (by rw [hcop]))
  have hmod_eq : ((c n).num : ZMod p) = (f_val : ZMod p) * (((c n).den : ℤ) : ZMod p) := by
    have hmod := congrArg (fun x : ℤ => (x : ZMod p)) hint_eq
    push_cast at hmod
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    rw [hp0, zero_mul, zero_mul] at hmod
    have hsub0 : ((c n).num : ZMod p) - (f_val : ZMod p) * (((c n).den : ℤ) : ZMod p) = 0 := by
      have := (mul_eq_zero.mp hmod).resolve_left h2u_ne
      simpa using this
    exact sub_eq_zero.mp hsub0
  have hf_mod : (f_val : ZMod p) =
      PowerSeries.coeff n (OMA.P_oeis_a280443_R1_H1.halfSeries p) := by
    dsimp [f_val]
    rw [← OMA.P_oeis_a280443_R1_H1.approxSeries_map_eq_halfSeries hodd hr,
      PowerSeries.coeff_map]
    rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hmod_eq, mul_eq_zero,
    or_iff_left hden_ne, hf_mod, OMA.P_oeis_a280443_R1_H1.halfSeries_coeff hp hodd n]
