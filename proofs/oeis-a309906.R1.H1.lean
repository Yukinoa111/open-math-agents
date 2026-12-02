import OMAReductions.R_oeis_a309906_R1

-- Step oeis-a309906.R1.H1: hypothesis H1 of reduction oeis-a309906.R1
-- Credit: @Yukinoa111 (follows the local congruence / CRT outline from desk note #947918 by @Aranduil)

open Finset Polynomial OMA.S_oeis_a309906
open scoped BigOperators

namespace OMA.P_oeis_a309906_R1_H1

/-! ### Part 1: Finite Chinese Remainder Theorem and primitive-root avoidance -/

private theorem finset_crt (s : Finset ℕ) (m r : ℕ → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ a : ℕ, ∀ i ∈ s, a ≡ r i [MOD m i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨a_s, ha_s⟩ := ih fun i hi j hj hij =>
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcop_prod : Nat.Coprime (m x) (∏ i ∈ s, m i) :=
      Nat.coprime_prod_right_iff.mpr fun i hi =>
        hcop x (mem_insert_self x s) i (mem_insert_of_mem hi) (fun h => hx (h ▸ hi))
    let res := Nat.chineseRemainder hcop_prod (r x) a_s
    refine ⟨res.1, fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | his
    · exact res.2.1
    · exact (res.2.2.of_dvd (Finset.dvd_prod_of_mem m his)).trans (ha_s i his)

private theorem exists_not_dvd_pow_sub_one {p n : ℕ} (hp : p.Prime) (hndvd : ¬ (p - 1) ∣ n) :
    ∃ g : ℕ, ¬ p ∣ g ∧ ¬ p ∣ g ^ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hne : u ^ n ≠ 1 := by
    intro h
    exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one h)
  let g : ℕ := (u : ZMod p).val
  have hg_cast : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val (u : ZMod p)
  have hgp : ¬ p ∣ g := by
    intro hdiv
    have hz : (g : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff g p).mpr hdiv
    rw [hg_cast] at hz
    exact Units.ne_zero u hz
  have hg_pos : 1 ≤ g := by
    by_contra h
    have hg0 : g = 0 := by omega
    exact hgp (hg0 ▸ dvd_zero p)
  refine ⟨g, hgp, ?_⟩
  intro hdiv
  have hz : ((g ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hpow1 : 1 ≤ g ^ n := Nat.one_le_pow n g hg_pos
  rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one, hg_cast] at hz
  have hu1 : ((u ^ n : (ZMod p)ˣ) : ZMod p) = 1 := by
    simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp hz
  exact hne (Units.ext hu1)

/-! ### Part 2: Cyclotomic evaluations modulo `8`, `p^2`, and `p` -/

private theorem eval_cyclotomic_mod_eq {d m : ℕ} {x y : ℤ} (h : (m : ℤ) ∣ x - y) :
    (m : ℤ) ∣ eval x (cyclotomic d ℤ) - eval y (cyclotomic d ℤ) :=
  h.trans (Polynomial.sub_dvd_eval_sub x y (cyclotomic d ℤ))

private theorem prime_pow_unique {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ^ (a + 1) = q ^ (b + 1)) : p = q ∧ a = b := by
  have hd1 : p ∣ q ^ (b + 1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero a)
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd1)
  subst hpq
  have hab : a + 1 = b + 1 := Nat.pow_right_injective hp.two_le h
  exact ⟨rfl, by omega⟩

private theorem not_dvd_eval_one_cyclotomic {d p : ℕ} (hp : p.Prime) (hd1 : d ≠ 1)
    (hnp : ∀ k : ℕ, d ≠ p ^ (k + 1)) : ¬ (p : ℤ) ∣ eval 1 (cyclotomic d ℤ) := by
  by_cases hpp : ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, d = q ^ (k + 1)
  · obtain ⟨q, hq, k, rfl⟩ := hpp
    have : Fact q.Prime := ⟨hq⟩
    rw [Polynomial.eval_one_cyclotomic_prime_pow k]
    intro hdiv
    have hnat : p ∣ q := Int.ofNat_dvd.mp hdiv
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hnat
    exact hnp k (hpq ▸ rfl)
  · have hnot : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ d := by
      intro q hq k hk
      cases k with
      | zero => exact hd1 (by simpa using hk.symm)
      | succ k => exact hpp ⟨q, hq, k, hk.symm⟩
    rw [Polynomial.eval_one_cyclotomic_not_prime_pow hnot]
    intro hdiv
    have : p ∣ 1 := Int.ofNat_dvd.mp hdiv
    exact hp.not_dvd_one this

private theorem minFac_prime_pow {p k : ℕ} (hp : p.Prime) : (p ^ (k + 1)).minFac = p := by
  have hne1 : p ^ (k + 1) ≠ 1 := by
    have : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    omega
  have hpr : (p ^ (k + 1)).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ (k + 1)).minFac ∣ p ^ (k + 1) := Nat.minFac_dvd _
  exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hdvd)

private theorem cyclotomic_two_pow_mod_eight {k x : ℕ} (hx : x ≡ 3 [MOD 8]) :
    (8 : ℤ) ∣ eval (x : ℤ) (cyclotomic (2 ^ (k + 2)) ℤ) - 2 := by
  have hev : eval (x : ℤ) (cyclotomic (2 ^ (k + 2)) ℤ) = (x : ℤ) ^ (2 ^ (k + 1)) + 1 := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  rw [hev]
  change ((8 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hx8 : (x : ZMod 8) = 3 := by
    have := (ZMod.natCast_eq_natCast_iff x 3 8).mpr hx
    simpa using this
  have hsq : (x : ZMod 8) ^ 2 = 1 := by rw [hx8]; decide
  have hpow : (x : ZMod 8) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ' 2 k, pow_mul, hsq, one_pow]
  push_cast
  rw [hpow]
  decide

private theorem cyclotomic_odd_prime_pow_mod_sq {p k x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : x ≡ 1 + p [MOD p ^ 2]) :
    ((p ^ 2 : ℕ) : ℤ) ∣ eval (x : ℤ) (cyclotomic (p ^ (k + 1)) ℤ) - (p : ℤ) := by
  have hev : eval (x : ℤ) (cyclotomic (p ^ (k + 1)) ℤ) =
      ∑ i ∈ range p, ((x : ℤ) ^ (p ^ k)) ^ i := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
    simp [Polynomial.eval_finsetSum]
  rw [hev, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    simpa [sq] using this
  have hx_mod : (x : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) := by
    have := (ZMod.natCast_eq_natCast_iff x (1 + p) (p ^ 2)).mpr hx
    simpa using this
  have hpow_lin : ∀ (u : ZMod (p ^ 2)) (m : ℕ),
      (1 + (p : ZMod (p ^ 2)) * u) ^ m = 1 + (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u := by
    intro u m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1 + (p : ZMod (p ^ 2)) * u) m, ih]
      have hkill : (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u * ((p : ZMod (p ^ 2)) * u) = 0 := by
        calc
          _ = (m : ZMod (p ^ 2)) * u * u * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
          _ = 0 := by rw [hp2_zero, mul_zero]
      calc
        (1 + (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u) * (1 + (p : ZMod (p ^ 2)) * u) =
            1 + ((m : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * u +
              (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u * ((p : ZMod (p ^ 2)) * u) := by ring
        _ = 1 + ((m + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u := by
          rw [hkill, add_zero, Nat.cast_add, Nat.cast_one]
  have hy_form : ∃ u : ZMod (p ^ 2),
      (x : ZMod (p ^ 2)) ^ (p ^ k) = 1 + (p : ZMod (p ^ 2)) * u := by
    cases k with
    | zero =>
      refine ⟨1, ?_⟩
      simp [hx_mod]
    | succ k =>
      refine ⟨0, ?_⟩
      have hxp : (x : ZMod (p ^ 2)) ^ p = 1 := by
        have h1 := hpow_lin 1 p
        rw [mul_one, ← hx_mod] at h1
        rw [h1, mul_one, hp2_zero, add_zero]
      rw [pow_succ' p k, pow_mul, hxp, one_pow, mul_zero, add_zero]
  obtain ⟨u, hu⟩ := hy_form
  have hsum_dvd : p ∣ ∑ i ∈ range p, i := by
    have hodd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨q, hq⟩ := hodd
    have h2 := Finset.sum_range_id_mul_two p
    have h1 : (∑ i ∈ range p, i) * 2 = (p * q) * 2 := by
      have : p - 1 = 2 * q := by omega
      rw [h2, this]; ring
    refine ⟨q, ?_⟩
    omega
  have hsum_p_zero : ((∑ i ∈ range p, i : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    obtain ⟨q, hq⟩ := hsum_dvd
    rw [hq, Nat.cast_mul, mul_assoc, mul_comm (q : ZMod (p ^ 2)), ← mul_assoc, hp2_zero, zero_mul]
  push_cast
  rw [hu]
  have hterm : ∑ i ∈ range p, (1 + (p : ZMod (p ^ 2)) * u) ^ i =
      ∑ i ∈ range p, (1 + (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u) :=
    sum_congr rfl fun i _ => hpow_lin u i
  rw [hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hrest : ∑ i ∈ range p, (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * u = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hcast : ∑ i ∈ range p, (i : ZMod (p ^ 2)) = ((∑ i ∈ range p, i : ℕ) : ZMod (p ^ 2)) := by
      simp
    rw [hcast, hsum_p_zero, zero_mul]
  rw [hrest, add_zero, sub_self]

/-! ### Part 3: Prime sets and divisor allocation `cDiv` -/

private def S_fix (n : ℕ) : Finset ℕ :=
  if n % 2 = 1 then ∅
  else (Finset.Icc 3 (n + 1)).filter (fun p => p.Prime ∧ (p - 1) ∣ n)

private def S_div (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S_fix n)

private theorem mem_S_fix_iff {n p : ℕ} :
    p ∈ S_fix n ↔ n % 2 = 0 ∧ p.Prime ∧ 3 ≤ p ∧ p ≤ n + 1 ∧ (p - 1) ∣ n := by
  unfold S_fix
  by_cases h : n % 2 = 1
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp only [mem_filter, mem_Icc]; constructor
    · rintro ⟨⟨h3, hn1⟩, hp, hd⟩; exact ⟨by omega, hp, h3, hn1, hd⟩
    · rintro ⟨_, hp, h3, hn1, hd⟩; exact ⟨⟨h3, hn1⟩, hp, hd⟩

private theorem S_fix_prime {n p : ℕ} (hp : p ∈ S_fix n) : p.Prime :=
  (mem_S_fix_iff.mp hp).2.1

private theorem S_fix_ne_two {n p : ℕ} (hp : p ∈ S_fix n) : p ≠ 2 := by
  have := (mem_S_fix_iff.mp hp).2.2.1; omega

private theorem S_div_props {n p : ℕ} (hn : 0 < n) (hp : p ∈ S_div n) :
    p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ ¬ (p - 1) ∣ n := by
  unfold S_div at hp
  obtain ⟨hpf, hp2, hnot⟩ := mem_filter.mp hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
  refine ⟨hpr, hp2, hdvd, ?_⟩
  intro hd1
  by_cases hodd : n % 2 = 1
  · have hev : 2 ∣ p - 1 := by
      have := hpr.odd_of_ne_two hp2
      obtain ⟨q, hq⟩ := this; exact ⟨q, by omega⟩
    have h2n : 2 ∣ n := hev.trans hd1
    omega
  · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    have hple : p ≤ n + 1 := (Nat.le_of_dvd hn hdvd).trans (Nat.le_succ n)
    exact hnot (mem_S_fix_iff.mpr ⟨by omega, hpr, hp3, hple, hd1⟩)

private noncomputable def cDiv (n d : ℕ) : ℕ := by
  classical
  exact if d = 1 then 2 * ∏ p ∈ S_fix n, p
    else if d = 2 then 4
    else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2
    else if d.minFac ∈ S_fix n ∧ ∃ k : ℕ, d = d.minFac ^ (k + 1) then d.minFac
    else 1

private theorem cDiv_pos (n d : ℕ) : 0 < cDiv n d := by
  classical
  unfold cDiv
  split_ifs with h1 h2 h3 h4
  · exact Nat.mul_pos (by decide) (Finset.prod_pos fun p hp => (S_fix_prime hp).pos)
  · decide
  · decide
  · exact (S_fix_prime h4.1).pos
  · decide

open Classical in
private theorem cDiv_factor_ne_one {n d : ℕ} (hd1 : d ≠ 1) :
    cDiv n d =
      (if d = 2 then 4 else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) *
        ∏ p ∈ S_fix n, (if ∃ k : ℕ, d = p ^ (k + 1) then p else 1) := by
  unfold cDiv
  rw [if_neg hd1]
  by_cases h2 : d = 2
  · rw [if_pos h2, if_pos h2]
    have hprod : ∏ p ∈ S_fix n, (if ∃ k : ℕ, d = p ^ (k + 1) then p else 1) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [if_neg]
      rintro ⟨k, hk⟩
      have hne := S_fix_ne_two hp
      have h2eq : p ^ (k + 1) = 2 ^ (0 + 1) := by rw [← hk, h2]; simp
      exact hne (prime_pow_unique (S_fix_prime hp) Nat.prime_two h2eq).1
    rw [hprod, mul_one]
  · rw [if_neg h2, if_neg h2]
    by_cases h2k : ∃ k : ℕ, d = 2 ^ (k + 2)
    · rw [if_pos h2k, if_pos h2k]
      obtain ⟨k0, rfl⟩ := h2k
      have hprod : ∏ p ∈ S_fix n, (if ∃ k : ℕ, 2 ^ (k0 + 2) = p ^ (k + 1) then p else 1) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        rw [if_neg]
        rintro ⟨k, hk⟩
        have hne := S_fix_ne_two hp
        exact hne (prime_pow_unique (S_fix_prime hp) Nat.prime_two hk.symm).1
      rw [hprod, mul_one]
    · rw [if_neg h2k, if_neg h2k, one_mul]
      by_cases hp : d.minFac ∈ S_fix n ∧ ∃ k : ℕ, d = d.minFac ^ (k + 1)
      · rw [if_pos hp]
        obtain ⟨hmem, k0, hpow⟩ := hp
        rw [Finset.prod_eq_single d.minFac]
        · rw [if_pos ⟨k0, hpow⟩]
        · intro q hq hne
          rw [if_neg]
          rintro ⟨k, hk⟩
          have hqeq : q ^ (k + 1) = d.minFac ^ (k0 + 1) := hk.symm.trans hpow
          exact hne (prime_pow_unique (S_fix_prime hq) (S_fix_prime hmem) hqeq).1
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hp]
        symm
        apply Finset.prod_eq_one
        intro p hmem
        rw [if_neg]
        rintro ⟨k, rfl⟩
        have hmf : (p ^ (k + 1)).minFac = p := minFac_prime_pow (S_fix_prime hmem)
        exact hp ⟨by rw [hmf]; exact hmem, k, by rw [hmf]⟩

open Classical in
private theorem card_prime_pow_divisors {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    ((n.divisors.erase 1).filter (fun d => ∃ k : ℕ, d = p ^ (k + 1))).card = n.factorization p := by
  have hbij : ((n.divisors.erase 1).filter (fun d => ∃ k : ℕ, d = p ^ (k + 1))) =
      (range (n.factorization p)).image (fun k => p ^ (k + 1)) := by
    ext d
    simp only [mem_filter, mem_erase, Nat.mem_divisors, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hd1, hdn, _⟩, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      have hle : k + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hdn
      omega
    · rintro ⟨k, hk, rfl⟩
      have h1 : p ^ (k + 1) ≠ 1 := by
        have : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
        omega
      have hdvd : p ^ (k + 1) ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
      exact ⟨⟨h1, hdvd, hn.ne'⟩, k, rfl⟩
  rw [hbij, card_image_of_injective]
  · exact card_range _
  · intro a b hab
    have := Nat.pow_right_injective hp.two_le hab
    omega

open Classical in
private theorem prod_cDiv_eq_fixedPart {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, cDiv n d = fixedPart n := by
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  rw [← Finset.mul_prod_erase _ _ h1mem]
  have hc1 : cDiv n 1 = 2 * ∏ p ∈ S_fix n, p := by simp [cDiv]
  rw [hc1]
  by_cases hodd : n % 2 = 1
  · unfold fixedPart
    rw [if_pos hodd]
    have hS : S_fix n = ∅ := by unfold S_fix; rw [if_pos hodd]
    rw [hS, prod_empty, mul_one]
    have hrest : ∏ d ∈ n.divisors.erase 1, cDiv n d = 1 := by
      apply Finset.prod_eq_one
      intro d hd
      obtain ⟨hd1, hdn⟩ := mem_erase.mp hd
      have hdd : d ∣ n := Nat.dvd_of_mem_divisors hdn
      have hd_odd : ¬ 2 ∣ d := fun h2 => by have := h2.trans hdd; omega
      rw [cDiv_factor_ne_one hd1, hS, prod_empty, mul_one]
      rw [if_neg (fun h : d = 2 => hd_odd (h ▸ dvd_rfl)), if_neg]
      rintro ⟨k, rfl⟩
      exact hd_odd (dvd_pow_self 2 (by omega))
    rw [hrest, mul_one]
  · unfold fixedPart
    rw [if_neg hodd]
    have hS_eq : S_fix n = (Finset.Icc 3 (n + 1)).filter (fun p => p.Prime ∧ (p - 1) ∣ n) := by
      unfold S_fix; rw [if_neg hodd]
    have hprod_ne1 : ∏ d ∈ n.divisors.erase 1, cDiv n d =
        (∏ d ∈ n.divisors.erase 1,
          if d = 2 then 4 else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) *
        ∏ p ∈ S_fix n, ∏ d ∈ n.divisors.erase 1, (if ∃ k : ℕ, d = p ^ (k + 1) then p else 1) := by
      calc
        ∏ d ∈ n.divisors.erase 1, cDiv n d =
            ∏ d ∈ n.divisors.erase 1,
              ((if d = 2 then 4 else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) *
                ∏ p ∈ S_fix n, (if ∃ k : ℕ, d = p ^ (k + 1) then p else 1)) :=
          prod_congr rfl fun d hd => cDiv_factor_ne_one (mem_erase.mp hd).1
        _ = (∏ d ∈ n.divisors.erase 1,
              if d = 2 then 4 else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) *
            ∏ d ∈ n.divisors.erase 1, ∏ p ∈ S_fix n, (if ∃ k : ℕ, d = p ^ (k + 1) then p else 1) :=
          Finset.prod_mul_distrib
        _ = _ := by rw [Finset.prod_comm]
    rw [hprod_ne1]
    -- Evaluate the p = 2 part
    have h2mem : 2 ∈ n.divisors.erase 1 := by
      rw [mem_erase, Nat.mem_divisors]
      exact ⟨by decide, by omega, hn.ne'⟩
    have hv2_pos : 1 ≤ n.factorization 2 := by
      have : 2 ^ 1 ∣ n := by simp; omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp this
    have h2part : (∏ d ∈ n.divisors.erase 1,
        if d = 2 then 4 else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) =
        2 ^ (n.factorization 2 + 1) := by
      rw [← Finset.mul_prod_erase _ _ h2mem, if_pos rfl]
      have herase : ∏ d ∈ (n.divisors.erase 1).erase 2,
          (if d = 2 then 4 else if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) =
          ∏ d ∈ (n.divisors.erase 1).erase 2, (if ∃ k : ℕ, d = 2 ^ (k + 2) then 2 else 1) := by
        apply prod_congr rfl
        intro d hd
        rw [if_neg (mem_erase.mp hd).1]
      rw [herase, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : ((n.divisors.erase 1).erase 2).filter (fun d => ∃ k : ℕ, d = 2 ^ (k + 2)) =
          ((n.divisors.erase 1).filter (fun d => ∃ k : ℕ, d = 2 ^ (k + 1))).erase 2 := by
        ext d
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨hd2, hd1, hdn⟩, k, rfl⟩
          exact ⟨hd2, ⟨hd1, hdn⟩, k + 1, rfl⟩
        · rintro ⟨hd2, ⟨hd1, hdn⟩, k, rfl⟩
          cases k with
          | zero => exact absurd rfl hd2
          | succ k => exact ⟨⟨hd2, hd1, hdn⟩, k, rfl⟩
      rw [hfilt, card_erase_of_mem (by
        rw [mem_filter]; exact ⟨h2mem, 0, by simp⟩),
        card_prime_pow_divisors hn Nat.prime_two]
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      congr 1; omega
    -- Evaluate the odd p ∈ S_fix n part
    have hppart : ∀ p ∈ S_fix n,
        (∏ d ∈ n.divisors.erase 1, if ∃ k : ℕ, d = p ^ (k + 1) then p else 1) =
          p ^ (n.factorization p) := by
      intro p hp
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        card_prime_pow_divisors hn (S_fix_prime hp)]
    rw [h2part, prod_congr rfl hppart, ← hS_eq]
    calc
      2 * (∏ p ∈ S_fix n, p) * (2 ^ (n.factorization 2 + 1) * ∏ p ∈ S_fix n, p ^ n.factorization p) =
          (2 * 2 ^ (n.factorization 2 + 1)) *
            ((∏ p ∈ S_fix n, p) * ∏ p ∈ S_fix n, p ^ n.factorization p) := by ring
      _ = 2 ^ (n.factorization 2 + 2) * ∏ p ∈ S_fix n, p ^ (n.factorization p + 1) := by
        rw [← pow_succ', ← Finset.prod_mul_distrib]
        congr 1
        apply prod_congr rfl
        intro p _; rw [pow_succ']

/-! ### Part 4: Polynomial division by a constant and irreducibility under affine map -/

private theorem exists_div_const_poly (P : ℤ[X]) (c : ℕ) (_hc : 0 < c)
    (hdvd : ∀ i : ℕ, (c : ℤ) ∣ P.coeff i) :
    ∃ F : ℤ[X], Polynomial.C (c : ℤ) * F = P := by
  let F : ℤ[X] := ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i / (c : ℤ))
  refine ⟨F, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul]
  dsimp [F]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial_same]
      exact Int.mul_ediv_cancel' (hdvd k)
    · intro i _ hik; exact Polynomial.coeff_monomial_of_ne _ hik.symm
    · intro h; exact absurd hk h
  · have hz : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [Finset.sum_eq_zero, mul_zero, hz]
    intro i hi
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hk (h ▸ hi))

private theorem coeff_dvd_comp_linear {Q : ℤ[X]} {c a M : ℕ}
    (hcM : c ∣ M) (hca : (c : ℤ) ∣ Q.eval (a : ℤ)) (i : ℕ) :
    (c : ℤ) ∣ (Q.comp (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X)).coeff i := by
  let φ : ℤ →+* ZMod c := Int.castRingHom (ZMod c)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change φ ((Q.comp (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X)).coeff i) = 0
  rw [← Polynomial.coeff_map, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
  have hM0 : φ (M : ℤ) = 0 := by
    change ((M : ℤ) : ZMod c) = 0
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff M c).mpr hcM
  rw [hM0, map_zero, zero_mul, add_zero, Polynomial.comp_C]
  have hev0 : (Q.map φ).eval (φ (a : ℤ)) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (φ.comp (RingHom.id ℤ)) (φ (a : ℤ)) Q = 0
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_id]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hca
  rw [hev0, map_zero, Polynomial.coeff_zero]

private theorem irreducible_comp_affine_rat {Q : ℚ[X]} (hQ : Irreducible Q)
    {a M : ℚ} (hM : M ≠ 0) :
    Irreducible (Q.comp (Polynomial.C a + Polynomial.C M * Polynomial.X)) := by
  let e : ℚ[X] ≃+* ℚ[X] :=
    { toFun := fun P => P.comp (Polynomial.C a + Polynomial.C M * Polynomial.X)
      invFun := fun P => P.comp (Polynomial.C (-a / M) + Polynomial.C M⁻¹ * Polynomial.X)
      left_inv := fun P => by
        dsimp only
        rw [Polynomial.comp_assoc]
        have hlin : (Polynomial.C a + Polynomial.C M * Polynomial.X).comp
            (Polynomial.C (-a / M) + Polynomial.C M⁻¹ * Polynomial.X) = Polynomial.X := by
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
          have h1 : M * (-a / M) = -a := by field_simp [hM]
          have h2 : M * M⁻¹ = 1 := mul_inv_cancel₀ hM
          rw [h1, h2, map_neg, map_one, one_mul]
          ring
        rw [hlin, Polynomial.comp_X]
      right_inv := fun P => by
        dsimp only
        rw [Polynomial.comp_assoc]
        have hlin : (Polynomial.C (-a / M) + Polynomial.C M⁻¹ * Polynomial.X).comp
            (Polynomial.C a + Polynomial.C M * Polynomial.X) = Polynomial.X := by
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
          have h1 : M⁻¹ * a = a / M := by field_simp [hM]
          have h2 : M⁻¹ * M = 1 := inv_mul_cancel₀ hM
          rw [h1, h2, map_one, one_mul, ← add_assoc, ← map_add]
          have h3 : -a / M + a / M = 0 := by ring
          rw [h3, map_zero, zero_add]
        rw [hlin, Polynomial.comp_X]
      map_mul' := fun P R => Polynomial.mul_comp P R _
      map_add' := fun _ _ => Polynomial.add_comp }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hQ

/-! ### Part 5: Distinct cyclotomic factors share only primes dividing `n` -/

private theorem prime_dvd_n_of_dvd_two_cyclotomic {n d e x q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hd : d ∈ n.divisors) (he : e ∈ n.divisors) (hne : d ≠ e)
    (hdx : (q : ℤ) ∣ eval (x : ℤ) (cyclotomic d ℤ))
    (hex : (q : ℤ) ∣ eval (x : ℤ) (cyclotomic e ℤ)) :
    q ∣ n := by
  have : Fact q.Prime := ⟨hq⟩
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hprod : ∏ k ∈ n.divisors, cyclotomic k (ZMod q) = Polynomial.X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn (ZMod q)
  have hroot_d : (cyclotomic d (ZMod q)).IsRoot (x : ZMod q) := by
    rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int d (ZMod q), Polynomial.eval_map,
      ← Int.cast_natCast x]
    change Polynomial.eval₂ (φ.comp (RingHom.id ℤ)) (φ (x : ℤ)) (cyclotomic d ℤ) = 0
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_id]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdx
  have hroot_e : (cyclotomic e (ZMod q)).IsRoot (x : ZMod q) := by
    rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int e (ZMod q), Polynomial.eval_map,
      ← Int.cast_natCast x]
    change Polynomial.eval₂ (φ.comp (RingHom.id ℤ)) (φ (x : ℤ)) (cyclotomic e ℤ) = 0
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_id]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hex
  have hdvd_d : Polynomial.X - Polynomial.C (x : ZMod q) ∣ cyclotomic d (ZMod q) :=
    Polynomial.dvd_iff_isRoot.mpr hroot_d
  have hdvd_e : Polynomial.X - Polynomial.C (x : ZMod q) ∣ cyclotomic e (ZMod q) :=
    Polynomial.dvd_iff_isRoot.mpr hroot_e
  have hprod_split : cyclotomic d (ZMod q) * cyclotomic e (ZMod q) ∣ Polynomial.X ^ n - 1 := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ hd]
    have he' : e ∈ n.divisors.erase d := mem_erase.mpr ⟨hne.symm, he⟩
    rw [← Finset.mul_prod_erase _ _ he', ← mul_assoc]
    exact dvd_mul_right _ _
  have hsq_dvd : (Polynomial.X - Polynomial.C (x : ZMod q)) ^ 2 ∣ Polynomial.X ^ n - 1 := by
    rw [sq]
    exact (mul_dvd_mul hdvd_d hdvd_e).trans hprod_split
  obtain ⟨R, hR⟩ := hsq_dvd
  -- Differentiate X^n - 1 = (X - C x)^2 * R and evaluate at x
  have hder := congrArg Polynomial.derivative hR
  have hder_lhs : Polynomial.derivative (Polynomial.X ^ n - (1 : (ZMod q)[X])) =
      Polynomial.C (n : ZMod q) * Polynomial.X ^ (n - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
  have hder_rhs_eval :
      (Polynomial.derivative ((Polynomial.X - Polynomial.C (x : ZMod q)) ^ 2 * R)).eval (x : ZMod q) = 0 := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hder_eval : (n : ZMod q) * (x : ZMod q) ^ (n - 1) = 0 := by
    have := congrArg (Polynomial.eval (x : ZMod q)) hder
    rw [hder_lhs, hder_rhs_eval] at this
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using this
  have hx_ne : (x : ZMod q) ≠ 0 := by
    intro hx0
    have hxn := congrArg (Polynomial.eval (x : ZMod q)) hR
    simp [hx0, zero_pow hn.ne'] at hxn
  have hn0 : (n : ZMod q) = 0 :=
    (mul_eq_zero.mp hder_eval).resolve_right (pow_ne_zero (n - 1) hx_ne)
  exact (ZMod.natCast_eq_zero_iff n q).mp hn0

end OMA.P_oeis_a309906_R1_H1

theorem OMA.solution : OMA.R_oeis_a309906_R1.H1 := by
  classical
  intro n hn
  let Sf := OMA.P_oeis_a309906_R1_H1.S_fix n
  let Sd := OMA.P_oeis_a309906_R1_H1.S_div n
  let Sall : Finset ℕ := insert 2 (Sf ∪ Sd)
  have h2_not_Sf : 2 ∉ Sf := fun h => OMA.P_oeis_a309906_R1_H1.S_fix_ne_two h rfl
  have h2_not_Sd : 2 ∉ Sd := fun h => (OMA.P_oeis_a309906_R1_H1.S_div_props hn h).2.1 rfl
  have hdisj_f_d : Disjoint Sf Sd := by
    rw [Finset.disjoint_left]
    intro p hpf hpd
    exact (Finset.mem_filter.mp hpd).2.2 hpf
  -- Pick primitive-root witness g_p for each p ∈ Sd
  have hex_g : ∀ p : ℕ, p ∈ Sd → ∃ g : ℕ, ¬ p ∣ g ∧ ¬ p ∣ g ^ n - 1 := by
    intro p hp
    obtain ⟨hpr, _, _, hnd⟩ := OMA.P_oeis_a309906_R1_H1.S_div_props hn hp
    exact OMA.P_oeis_a309906_R1_H1.exists_not_dvd_pow_sub_one hpr hnd
  choose g hg_dvd hg_pow using hex_g
  -- Define moduli and residues on Sall
  let modOf : ℕ → ℕ := fun p => if p = 2 then 8 else if p ∈ Sf then p ^ 2 else p
  let remOf : ℕ → ℕ := fun p =>
    if p = 2 then 3
    else if p ∈ Sf then 1 + p
    else if h : p ∈ Sd then g p h else 0
  have hSall_prime : ∀ p ∈ Sall, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hu
    · exact Nat.prime_two
    · rcases Finset.mem_union.mp hu with hf | hd
      · exact OMA.P_oeis_a309906_R1_H1.S_fix_prime hf
      · exact (OMA.P_oeis_a309906_R1_H1.S_div_props hn hd).1
  have hmod_pos : ∀ p ∈ Sall, 0 < modOf p := by
    intro p hp
    dsimp [modOf]
    split_ifs
    · decide
    · exact pow_pos (hSall_prime p hp).pos 2
    · exact (hSall_prime p hp).pos
  have hmod_cop : ∀ p ∈ Sall, ∀ q ∈ Sall, p ≠ q → Nat.Coprime (modOf p) (modOf q) := by
    intro p hp q hq hpq
    have hpr_p := hSall_prime p hp
    have hpr_q := hSall_prime q hq
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hpr_p hpr_q).mpr hpq
    have hmp : modOf p = p ^ (if p = 2 then 3 else if p ∈ Sf then 2 else 1) := by
      dsimp [modOf]; split_ifs with h1 <;> (try subst h1) <;> norm_num
    have hmq : modOf q = q ^ (if q = 2 then 3 else if q ∈ Sf then 2 else 1) := by
      dsimp [modOf]; split_ifs with h1 <;> (try subst h1) <;> norm_num
    rw [hmp, hmq]
    exact hcop_pq.pow _ _
  obtain ⟨a0, ha0⟩ := OMA.P_oeis_a309906_R1_H1.finset_crt Sall modOf remOf hmod_cop
  let M : ℕ := ∏ p ∈ Sall, modOf p
  have hM_pos : 0 < M := Finset.prod_pos hmod_pos
  have h8_dvd_M : 8 ∣ M := by
    have hmem : 2 ∈ Sall := Finset.mem_insert_self 2 _
    have := Finset.dvd_prod_of_mem modOf hmem
    simpa [modOf] using this
  have hM_ge8 : 8 ≤ M := Nat.le_of_dvd hM_pos h8_dvd_M
  let a : ℕ := a0 + M
  have ha_ge2 : 2 ≤ a := by omega
  have ha_mod : ∀ p ∈ Sall, a ≡ remOf p [MOD modOf p] := by
    intro p hp
    have hdiv : modOf p ∣ M := Finset.dvd_prod_of_mem modOf hp
    have hshift : a ≡ a0 [MOD modOf p] := by
      dsimp [a]
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
    exact hshift.trans (ha0 p hp)
  have hx_mod : ∀ (t : ℕ) (p : ℕ), p ∈ Sall → a + M * t ≡ remOf p [MOD modOf p] := by
    intro t p hp
    have hdiv : modOf p ∣ M * t := (Finset.dvd_prod_of_mem modOf hp).mul_right t
    have hshift : a + M * t ≡ a [MOD modOf p] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
    exact hshift.trans (ha_mod p hp)
  -- Local congruences at 2, p ∈ Sf, p ∈ Sd for x = a + M * t
  have hx_mod8 : ∀ t : ℕ, a + M * t ≡ 3 [MOD 8] := by
    intro t
    have := hx_mod t 2 (Finset.mem_insert_self 2 _)
    simpa [modOf, remOf] using this
  have hx_mod_Sf : ∀ (t : ℕ) {p : ℕ}, p ∈ Sf → a + M * t ≡ 1 + p [MOD p ^ 2] := by
    intro t p hp
    have hmem : p ∈ Sall := Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
    have hne2 : p ≠ 2 := OMA.P_oeis_a309906_R1_H1.S_fix_ne_two hp
    have := hx_mod t p hmem
    simpa [modOf, remOf, hne2, hp] using this
  have hx_mod_Sd : ∀ (t : ℕ) {p : ℕ} (hp : p ∈ Sd), a + M * t ≡ g p hp [MOD p] := by
    intro t p hp
    have hmem : p ∈ Sall := Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
    have hne2 : p ≠ 2 := (OMA.P_oeis_a309906_R1_H1.S_div_props hn hp).2.1
    have hnotf : p ∉ Sf := Finset.disjoint_right.mp hdisj_f_d hp
    have := hx_mod t p hmem
    simpa [modOf, remOf, hne2, hnotf, hp] using this
  -- Exact divisibility of eval (a + M * t) (cyclotomic d ℤ) at 2 and p ∈ Sf
  have h2_exact : ∀ (t : ℕ) {d : ℕ}, d ∈ n.divisors →
      let c := OMA.P_oeis_a309906_R1_H1.cDiv n d
      ((2 ^ (c.factorization 2) : ℕ) : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) ∧
      ¬ ((2 ^ (c.factorization 2 + 1) : ℕ) : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
    intro t d hd
    have hx8 := hx_mod8 t
    have hx2 : (2 : ℤ) ∣ ((a + M * t : ℕ) : ℤ) - 1 := by
      have : a + M * t ≡ 1 [MOD 2] := (hx8.of_dvd (by decide : 2 ∣ 8)).trans (by decide : 3 ≡ 1 [MOD 2])
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        push_cast
        have h := (ZMod.natCast_eq_natCast_iff (a + M * t) 1 2).mpr this
        simpa [sub_eq_zero] using h)
    by_cases hd1 : d = 1
    · subst hd1
      have hc1 : OMA.P_oeis_a309906_R1_H1.cDiv n 1 = 2 * ∏ p ∈ Sf, p := by
        simp [OMA.P_oeis_a309906_R1_H1.cDiv, Sf]
      have hprod_odd : ¬ 2 ∣ ∏ p ∈ Sf, p := by
        intro hdiv
        obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hdiv
        exact OMA.P_oeis_a309906_R1_H1.S_fix_ne_two hp
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (OMA.P_oeis_a309906_R1_H1.S_fix_prime hp)).mp h2p).symm
      have hv2 : (OMA.P_oeis_a309906_R1_H1.cDiv n 1).factorization 2 = 1 := by
        rw [hc1, Nat.factorization_mul (by decide)
          (Finset.prod_ne_zero_iff.mpr fun p hp => (OMA.P_oeis_a309906_R1_H1.S_fix_prime hp).ne_zero)]
        have hzero : (∏ p ∈ Sf, p).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hprod_odd
        rw [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, hzero, add_zero]
      dsimp only
      rw [hv2, Polynomial.cyclotomic_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, pow_one, Nat.cast_ofNat]
      refine ⟨hx2, ?_⟩
      intro h4
      have h4' : (4 : ℤ) ∣ ((a + M * t : ℕ) : ℤ) - 1 := by simpa using h4
      have hmod4 : a + M * t ≡ 1 [MOD 4] := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4'
        push_cast at hz
        exact (ZMod.natCast_eq_natCast_iff _ _ 4).mp (by simpa using sub_eq_zero.mp hz)
      have h34 : a + M * t ≡ 3 [MOD 4] := hx8.of_dvd (by decide : 4 ∣ 8)
      have : 3 ≡ 1 [MOD 4] := h34.symm.trans hmod4
      exact absurd this (by decide)
    · by_cases hd2 : d = 2
      · subst hd2
        have hc2 : OMA.P_oeis_a309906_R1_H1.cDiv n 2 = 4 := by
          simp [OMA.P_oeis_a309906_R1_H1.cDiv]
        have hv2 : (OMA.P_oeis_a309906_R1_H1.cDiv n 2).factorization 2 = 2 := by
          rw [hc2]
          have h4 : (4 : ℕ) = 2 ^ 2 := by decide
          rw [h4, Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
          simp
        dsimp only
        rw [hv2, Polynomial.cyclotomic_two]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have h8 : (8 : ℤ) ∣ ((a + M * t : ℕ) : ℤ) + 1 - 4 := by
          change ((8 : ℕ) : ℤ) ∣ _
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h := (ZMod.natCast_eq_natCast_iff (a + M * t) 3 8).mpr hx8
          rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, h]
          decide
        constructor
        · have h4 : (4 : ℤ) ∣ ((a + M * t : ℕ) : ℤ) + 1 - 4 :=
            (show (4 : ℤ) ∣ 8 by decide).trans h8
          have h4' : (4 : ℤ) ∣ ((a + M * t : ℕ) : ℤ) + 1 := by
            have := dvd_add h4 (dvd_refl (4 : ℤ))
            simpa using this
          simpa using h4'
        · intro h8'
          have h8'' : (8 : ℤ) ∣ ((a + M * t : ℕ) : ℤ) + 1 := by simpa using h8'
          have hsub := dvd_sub h8'' h8
          simp at hsub
      · by_cases hd2k : ∃ k : ℕ, d = 2 ^ (k + 2)
        · obtain ⟨k, rfl⟩ := hd2k
          have hck : OMA.P_oeis_a309906_R1_H1.cDiv n (2 ^ (k + 2)) = 2 := by
            unfold OMA.P_oeis_a309906_R1_H1.cDiv
            rw [if_neg hd1, if_neg hd2, if_pos ⟨k, rfl⟩]
          have hv2 : (OMA.P_oeis_a309906_R1_H1.cDiv n (2 ^ (k + 2))).factorization 2 = 1 := by
            rw [hck]; simp [Nat.Prime.factorization_self Nat.prime_two]
          dsimp only
          rw [hv2]
          have h8 := OMA.P_oeis_a309906_R1_H1.cyclotomic_two_pow_mod_eight (k := k) hx8
          constructor
          · have h2d : (2 : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic (2 ^ (k + 2)) ℤ) - 2 :=
              (show (2 : ℤ) ∣ 8 by decide).trans h8
            have := dvd_add h2d (dvd_refl (2 : ℤ))
            simpa using this
          · intro h4
            have h4' : (4 : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic (2 ^ (k + 2)) ℤ) := by
              simpa using h4
            have h4d : (4 : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic (2 ^ (k + 2)) ℤ) - 2 :=
              (show (4 : ℤ) ∣ 8 by decide).trans h8
            have hsub := dvd_sub h4' h4d
            simp at hsub
        · -- d is not a power of 2
          have hnd2 : ¬ 2 ∣ OMA.P_oeis_a309906_R1_H1.cDiv n d := by
            unfold OMA.P_oeis_a309906_R1_H1.cDiv
            rw [if_neg hd1, if_neg hd2, if_neg hd2k]
            split_ifs with h
            · intro hdiv
              exact OMA.P_oeis_a309906_R1_H1.S_fix_ne_two h.1
                ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
                  (OMA.P_oeis_a309906_R1_H1.S_fix_prime h.1)).mp hdiv).symm
            · decide
          have hv2 : (OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hnd2
          dsimp only
          rw [hv2]
          refine ⟨by simp, ?_⟩
          have hnp : ∀ k : ℕ, d ≠ 2 ^ (k + 1) := by
            intro k hk
            cases k with
            | zero => exact hd2 (by simpa using hk)
            | succ k => exact hd2k ⟨k, hk⟩
          have hnot1 := OMA.P_oeis_a309906_R1_H1.not_dvd_eval_one_cyclotomic Nat.prime_two hd1 hnp
          have hdiff := OMA.P_oeis_a309906_R1_H1.eval_cyclotomic_mod_eq (d := d) hx2
          intro h2div
          have h2div' : (2 : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by simpa using h2div
          exact hnot1 (by have := dvd_sub h2div' hdiff; simpa using this)
  have hSf_exact : ∀ (t : ℕ) {p d : ℕ}, p ∈ Sf → d ∈ n.divisors →
      let c := OMA.P_oeis_a309906_R1_H1.cDiv n d
      ((p ^ (c.factorization p) : ℕ) : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) ∧
      ¬ ((p ^ (c.factorization p + 1) : ℕ) : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
    intro t p d hp hd
    have hpr : p.Prime := OMA.P_oeis_a309906_R1_H1.S_fix_prime hp
    have hp2 : p ≠ 2 := OMA.P_oeis_a309906_R1_H1.S_fix_ne_two hp
    have hxp2 := hx_mod_Sf t hp
    have hxp_sub : (p : ℤ) ∣ ((a + M * t : ℕ) : ℤ) - 1 := by
      have h1 : a + M * t ≡ 1 [MOD p] := by
        have h0 := hxp2.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
        exact h0.trans (by rw [Nat.ModEq, Nat.add_mod_right])
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        push_cast
        have h := (ZMod.natCast_eq_natCast_iff (a + M * t) 1 p).mpr h1
        simpa [sub_eq_zero] using h)
    by_cases hd1 : d = 1
    · subst hd1
      have hc1 : OMA.P_oeis_a309906_R1_H1.cDiv n 1 = 2 * ∏ q ∈ Sf, q := by
        simp [OMA.P_oeis_a309906_R1_H1.cDiv, Sf]
      have hrest_ndvd : ¬ p ∣ 2 * ∏ q ∈ Sf.erase p, q := by
        intro hdiv
        rcases hpr.dvd_mul.mp hdiv with h2 | hprod
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2)
        · obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hprod
          obtain ⟨hqne, hqf⟩ := Finset.mem_erase.mp hq
          exact hqne ((Nat.prime_dvd_prime_iff_eq hpr
            (OMA.P_oeis_a309906_R1_H1.S_fix_prime hqf)).mp hpq).symm
      have hvp : (OMA.P_oeis_a309906_R1_H1.cDiv n 1).factorization p = 1 := by
        have hsplit : 2 * ∏ q ∈ Sf, q = p * (2 * ∏ q ∈ Sf.erase p, q) := by
          rw [← Finset.mul_prod_erase Sf _ hp]; ring
        rw [hc1, hsplit, Nat.factorization_mul hpr.ne_zero (by
          apply mul_ne_zero (by decide)
          exact Finset.prod_ne_zero_iff.mpr fun q hq =>
            (OMA.P_oeis_a309906_R1_H1.S_fix_prime (Finset.mem_erase.mp hq).2).ne_zero)]
        simp [hpr.factorization_self, Nat.factorization_eq_zero_of_not_dvd hrest_ndvd]
      dsimp only
      rw [hvp, Polynomial.cyclotomic_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, pow_one]
      refine ⟨hxp_sub, ?_⟩
      intro hp2_div
      have hp2_eq : ((p ^ 2 : ℕ) : ℤ) ∣ ((a + M * t : ℕ) : ℤ) - 1 - p := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h := (ZMod.natCast_eq_natCast_iff (a + M * t) (1 + p) (p ^ 2)).mpr hxp2
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_natCast, h]
        push_cast; ring
      have hp2_div' : ((p ^ 2 : ℕ) : ℤ) ∣ ((a + M * t : ℕ) : ℤ) - 1 := by simpa using hp2_div
      have : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
        have := dvd_sub hp2_div' hp2_eq; simpa using this
      have hnat : p ^ 2 ∣ p := Int.ofNat_dvd.mp this
      have hle := Nat.le_of_dvd hpr.pos hnat
      have := hpr.two_le
      nlinarith
    · by_cases hdp : ∃ k : ℕ, d = p ^ (k + 1)
      · obtain ⟨k, rfl⟩ := hdp
        have hmf : (p ^ (k + 1)).minFac = p := OMA.P_oeis_a309906_R1_H1.minFac_prime_pow hpr
        have hne2 : p ^ (k + 1) ≠ 2 := by
          intro h
          have h2eq : p ^ (k + 1) = 2 ^ (0 + 1) := by simpa using h
          exact hp2 (OMA.P_oeis_a309906_R1_H1.prime_pow_unique hpr Nat.prime_two h2eq).1
        have hne2k : ¬ ∃ j : ℕ, p ^ (k + 1) = 2 ^ (j + 2) := by
          rintro ⟨j, hj⟩
          exact hp2 (OMA.P_oeis_a309906_R1_H1.prime_pow_unique hpr Nat.prime_two hj).1
        have hcp : OMA.P_oeis_a309906_R1_H1.cDiv n (p ^ (k + 1)) = p := by
          unfold OMA.P_oeis_a309906_R1_H1.cDiv
          rw [if_neg hd1, if_neg hne2, if_neg hne2k,
            if_pos ⟨by rw [hmf]; exact hp, k, by rw [hmf]⟩, hmf]
        have hvp : (OMA.P_oeis_a309906_R1_H1.cDiv n (p ^ (k + 1))).factorization p = 1 := by
          rw [hcp]; simp [hpr.factorization_self]
        dsimp only
        rw [hvp]
        have hsq := OMA.P_oeis_a309906_R1_H1.cyclotomic_odd_prime_pow_mod_sq (k := k) hpr hp2 hxp2
        constructor
        · have hpd : (p : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic (p ^ (k + 1)) ℤ) - p :=
            (Int.ofNat_dvd.mpr (dvd_pow_self p (by decide : 2 ≠ 0))).trans hsq
          have := dvd_add hpd (dvd_refl (p : ℤ))
          simpa using this
        · intro hp2_div
          have hp2_div' : ((p ^ 2 : ℕ) : ℤ) ∣
              eval ((a + M * t : ℕ) : ℤ) (cyclotomic (p ^ (k + 1)) ℤ) := by simpa using hp2_div
          have : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
            have := dvd_sub hp2_div' hsq; simpa using this
          have hle := Nat.le_of_dvd hpr.pos (Int.ofNat_dvd.mp this)
          have := hpr.two_le
          nlinarith
      · -- d is not a power of p
        have hndp : ¬ p ∣ OMA.P_oeis_a309906_R1_H1.cDiv n d := by
          unfold OMA.P_oeis_a309906_R1_H1.cDiv
          rw [if_neg hd1]
          split_ifs with h2 h2k hm
          · intro hdiv
            have := hpr.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdiv)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp this)
          · intro hdiv; exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hdiv)
          · intro hdiv
            have heq := (Nat.prime_dvd_prime_iff_eq hpr
              (OMA.P_oeis_a309906_R1_H1.S_fix_prime hm.1)).mp hdiv
            obtain ⟨k, hk⟩ := hm.2
            exact hdp ⟨k, heq ▸ hk⟩
          · exact hpr.not_dvd_one
        have hvp : (OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hndp
        dsimp only
        rw [hvp]
        refine ⟨by simp, ?_⟩
        have hnp : ∀ k : ℕ, d ≠ p ^ (k + 1) := fun k hk => hdp ⟨k, hk⟩
        have hnot1 := OMA.P_oeis_a309906_R1_H1.not_dvd_eval_one_cyclotomic hpr hd1 hnp
        have hdiff := OMA.P_oeis_a309906_R1_H1.eval_cyclotomic_mod_eq (d := d) hxp_sub
        intro hpdiv
        have hpdiv' : (p : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by simpa using hpdiv
        exact hnot1 (by have := dvd_sub hpdiv' hdiff; simpa using this)
  -- Check that every prime factor of cDiv n d is in insert 2 Sf
  have hcDiv_primes : ∀ {d q : ℕ}, q.Prime → q ∣ OMA.P_oeis_a309906_R1_H1.cDiv n d →
      q = 2 ∨ q ∈ Sf := by
    intro d q hq hdiv
    unfold OMA.P_oeis_a309906_R1_H1.cDiv at hdiv
    split_ifs at hdiv with h1 h2 h3 h4
    · rcases hq.dvd_mul.mp hdiv with hq2 | hqp
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
      · obtain ⟨p, hp, hqp'⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqp
        have heq := (Nat.prime_dvd_prime_iff_eq hq (OMA.P_oeis_a309906_R1_H1.S_fix_prime hp)).mp hqp'
        exact Or.inr (heq ▸ hp)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hdiv)))
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (OMA.P_oeis_a309906_R1_H1.S_fix_prime h4.1)).mp hdiv
      exact Or.inr (heq ▸ h4.1)
    · exact absurd hdiv hq.not_dvd_one
  -- Prove cDiv n d ∣ M and (cDiv n d : ℤ) ∣ eval (a : ℤ) (cyclotomic d ℤ)
  have hcDiv_dvd_M : ∀ d : ℕ, OMA.P_oeis_a309906_R1_H1.cDiv n d ∣ M := by
    intro d
    unfold OMA.P_oeis_a309906_R1_H1.cDiv
    split_ifs with h1 h2 h3 h4
    · have h2M : 2 ∣ modOf 2 := by simp [modOf]
      have hSf_sub : insert 2 Sf ⊆ Sall := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpf
        · exact Finset.mem_insert_self 2 _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hpf)
      have hsub_dvd : (∏ p ∈ insert 2 Sf, modOf p) ∣ M :=
        Finset.prod_dvd_prod_of_subset _ _ modOf hSf_sub
      have hstep : 2 * ∏ p ∈ Sf, p ∣ ∏ p ∈ insert 2 Sf, modOf p := by
        rw [Finset.prod_insert h2_not_Sf]
        apply mul_dvd_mul h2M
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have hne2 := OMA.P_oeis_a309906_R1_H1.S_fix_ne_two hp
        simp [modOf, hne2, hp]
      exact hstep.trans hsub_dvd
    · exact (by decide : 4 ∣ 8).trans h8_dvd_M
    · exact (by decide : 2 ∣ 8).trans h8_dvd_M
    · have hmem_f : d.minFac ∈ Sf := h4.1
      have hmem : d.minFac ∈ Sall := Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem_f)
      have hne2 := OMA.P_oeis_a309906_R1_H1.S_fix_ne_two hmem_f
      have h1 : d.minFac ∣ modOf d.minFac := by simp [modOf, hne2, hmem_f]
      exact h1.trans (Finset.dvd_prod_of_mem modOf hmem)
    · exact one_dvd M
  have hcDiv_dvd_eval : ∀ (t : ℕ) {d : ℕ}, d ∈ n.divisors →
      ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) ∣
        eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
    intro t d hd
    have hpos_val : 0 < eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) :=
      Polynomial.cyclotomic_pos' d (by exact_mod_cast (show 1 < a + M * t by omega))
    let val : ℕ := (eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ)).toNat
    have hval_eq : (val : ℤ) = eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) :=
      Int.toNat_of_nonneg hpos_val.le
    rw [← hval_eq, Int.ofNat_dvd]
    have hval_ne : val ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero] at hval_eq; omega
    have hc_ne : OMA.P_oeis_a309906_R1_H1.cDiv n d ≠ 0 :=
      (OMA.P_oeis_a309906_R1_H1.cDiv_pos n d).ne'
    rw [← Nat.factorization_le_iff_dvd hc_ne hval_ne]
    intro q
    by_cases hq : q.Prime
    · by_cases hqc : q ∣ OMA.P_oeis_a309906_R1_H1.cDiv n d
      · rcases hcDiv_primes hq hqc with rfl | hqf
        · have hdiv := (h2_exact t hd).1
          rw [← hval_eq, Int.ofNat_dvd] at hdiv
          exact (Nat.prime_two.pow_dvd_iff_le_factorization hval_ne).mp hdiv
        · have hdiv := (hSf_exact t hqf hd).1
          rw [← hval_eq, Int.ofNat_dvd] at hdiv
          exact (hq.pow_dvd_iff_le_factorization hval_ne).mp hdiv
      · rw [Nat.factorization_eq_zero_of_not_dvd hqc]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _
  -- Construct F d in ℤ[X] satisfying C (cDiv n d : ℤ) * F d = (cyclotomic d ℤ).comp (C a + C M * X)
  have hex_F : ∀ d : ℕ, ∃ Fd : ℤ[X],
      d ∈ n.divisors →
        Polynomial.C ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) * Fd =
          (cyclotomic d ℤ).comp (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X) := by
    intro d
    by_cases hd : d ∈ n.divisors
    · have hca : ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) ∣ eval (a : ℤ) (cyclotomic d ℤ) := by
        simpa using hcDiv_dvd_eval 0 hd
      obtain ⟨Fd, hFd⟩ := OMA.P_oeis_a309906_R1_H1.exists_div_const_poly
        ((cyclotomic d ℤ).comp (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X))
        (OMA.P_oeis_a309906_R1_H1.cDiv n d) (OMA.P_oeis_a309906_R1_H1.cDiv_pos n d)
        (fun i => OMA.P_oeis_a309906_R1_H1.coeff_dvd_comp_linear (hcDiv_dvd_M d) hca i)
      exact ⟨Fd, fun _ => hFd⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose F hF using hex_F
  refine ⟨a, M, F, hM_pos, ?_, ?_, ?_⟩
  · -- Condition 1: Irreducible over ℚ and positive leadingCoeff
    intro d hd
    have hFd := hF d hd
    have hc_pos : 0 < OMA.P_oeis_a309906_R1_H1.cDiv n d := OMA.P_oeis_a309906_R1_H1.cDiv_pos n d
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    constructor
    · -- Irreducible over ℚ
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hFd
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_cyclotomic_int] at hmap
      simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
      have hirr_comp : Irreducible ((cyclotomic d ℚ).comp
          (Polynomial.C (a : ℚ) + Polynomial.C (M : ℚ) * Polynomial.X)) :=
        OMA.P_oeis_a309906_R1_H1.irreducible_comp_affine_rat
          (Polynomial.cyclotomic.irreducible_rat hd_pos) (by exact_mod_cast hM_pos.ne')
      have hunit : IsUnit (Polynomial.C ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℚ)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hc_pos.ne'))
      have hassoc : Associated (Polynomial.C ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℚ) *
          (F d).map (Int.castRingHom ℚ)) ((F d).map (Int.castRingHom ℚ)) := by
        obtain ⟨u, hu⟩ := hunit
        exact Associated.symm ⟨u, by rw [hu, mul_comm]⟩
      rw [← hmap] at hirr_comp
      exact (hassoc.irreducible_iff).mp hirr_comp
    · -- Positive leadingCoeff
      have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have hdeg_lt : (Polynomial.C (a : ℤ)).degree < (Polynomial.C (M : ℤ) * Polynomial.X).degree := by
        rw [Polynomial.degree_C_mul_X hM_ne]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      have hlin_lc : (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X).leadingCoeff =
          (M : ℤ) := by
        rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt, Polynomial.leadingCoeff_C_mul_X]
      have hlin_deg : (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_right_of_degree_lt hdeg_lt,
          Polynomial.natDegree_C_mul_X _ hM_ne]
      have hcomp_lc : ((cyclotomic d ℤ).comp
          (Polynomial.C (a : ℤ) + Polynomial.C (M : ℤ) * Polynomial.X)).leadingCoeff =
          (M : ℤ) ^ (cyclotomic d ℤ).natDegree := by
        have hmon := Polynomial.cyclotomic.monic d ℤ
        rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; decide), hmon.leadingCoeff,
          one_mul, hlin_lc]
      have hlc_eq : ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) * (F d).leadingCoeff =
          (M : ℤ) ^ (cyclotomic d ℤ).natDegree := by
        have := congrArg Polynomial.leadingCoeff hFd
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc] at this
        exact this
      have hM_pow_pos : (0 : ℤ) < (M : ℤ) ^ (cyclotomic d ℤ).natDegree :=
        pow_pos (by exact_mod_cast hM_pos) _
      have hc_int_pos : (0 : ℤ) < ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) := by
        exact_mod_cast hc_pos
      nlinarith
  · -- Condition 2: Admissibility for every prime q
    intro q hq
    by_cases hqM : q ∣ M
    · -- q ∈ Sall: t = 0 works
      refine ⟨0, ?_, ?_⟩
      · -- ¬ q ∣ a
        have hq_Sall : q ∈ Sall := by
          obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqM
          have hpr_p := hSall_prime p hp
          dsimp [modOf] at hqp
          split_ifs at hqp with h1 h2
          · have : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hqp)
            have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
            exact hq2 ▸ Finset.mem_insert_self 2 _
          · have : q ∣ p := hq.dvd_of_dvd_pow hqp
            exact ((Nat.prime_dvd_prime_iff_eq hq hpr_p).mp this) ▸ hp
          · exact ((Nat.prime_dvd_prime_iff_eq hq hpr_p).mp hqp) ▸ hp
        simp only [mul_zero, add_zero]
        rcases Finset.mem_insert.mp hq_Sall with rfl | hu
        · have := (hx_mod8 0).of_dvd (by decide : 2 ∣ 8)
          simp only [mul_zero, add_zero] at this
          intro h2a
          have h0 : a ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr h2a
          exact absurd (h0.symm.trans this) (by decide)
        · rcases Finset.mem_union.mp hu with hqf | hqd
          · have := (hx_mod_Sf 0 hqf).of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
            simp only [mul_zero, add_zero] at this
            intro hqa
            have h0 : a ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqa
            have h1 : 0 ≡ 1 [MOD q] := (h0.symm.trans this).trans (by
              rw [Nat.ModEq, Nat.add_mod_right])
            have : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp h1.symm
            exact hq.not_dvd_one this
          · have := hx_mod_Sd 0 hqd
            simp only [mul_zero, add_zero] at this
            intro hqa
            have h0 : g q hqd ≡ 0 [MOD q] := this.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqa)
            exact hg_dvd q hqd (Nat.modEq_zero_iff_dvd.mp h0)
      · -- ∀ d ∈ n.divisors, ¬ (q : ℤ) ∣ (F d).eval 0
        have hq_Sall : q ∈ Sall := by
          obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqM
          have hpr_p := hSall_prime p hp
          dsimp [modOf] at hqp
          split_ifs at hqp with h1 h2
          · have : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hqp)
            exact ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this) ▸ Finset.mem_insert_self 2 _
          · have : q ∣ p := hq.dvd_of_dvd_pow hqp
            exact ((Nat.prime_dvd_prime_iff_eq hq hpr_p).mp this) ▸ hp
          · exact ((Nat.prime_dvd_prime_iff_eq hq hpr_p).mp hqp) ▸ hp
        intro d hd hdiv
        have hev_eq : ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) * (F d).eval 0 =
            eval (a : ℤ) (cyclotomic d ℤ) := by
          have := congrArg (Polynomial.eval (0 : ℤ)) (hF d hd)
          simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_X] using this
        rcases Finset.mem_insert.mp hq_Sall with rfl | hu
        · have h2pow : ((2 ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization 2) : ℕ) : ℤ) ∣
              ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) :=
            Int.ofNat_dvd.mpr (Nat.ordProj_dvd _ 2)
          have hmul : ((2 ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization 2 + 1) : ℕ) : ℤ) ∣
              eval (a : ℤ) (cyclotomic d ℤ) := by
            rw [← hev_eq, pow_succ, Nat.cast_mul]
            exact mul_dvd_mul h2pow hdiv
          exact (h2_exact 0 hd).2 (by simpa using hmul)
        · rcases Finset.mem_union.mp hu with hqf | hqd
          · have hqpow : ((q ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization q) : ℕ) : ℤ) ∣
                ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) :=
              Int.ofNat_dvd.mpr (Nat.ordProj_dvd _ q)
            have hmul : ((q ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization q + 1) : ℕ) : ℤ) ∣
                eval (a : ℤ) (cyclotomic d ℤ) := by
              rw [← hev_eq, pow_succ, Nat.cast_mul]
              exact mul_dvd_mul hqpow hdiv
            exact (hSf_exact 0 hqf hd).2 (by simpa using hmul)
          · have hq_phi : (q : ℤ) ∣ eval (a : ℤ) (cyclotomic d ℤ) :=
              hev_eq ▸ dvd_mul_of_dvd_right hdiv _
            have hq_xn : (q : ℤ) ∣ (a : ℤ) ^ n - 1 := by
              have hprod := congrArg (Polynomial.eval (a : ℤ))
                (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
              simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_one] at hprod
              rw [← hprod]
              exact hq_phi.trans (Finset.dvd_prod_of_mem _ hd)
            have ha_mod_g := hx_mod_Sd 0 hqd
            simp only [mul_zero, add_zero] at ha_mod_g
            have hgn_pos : 1 ≤ g q hqd ^ n := Nat.one_le_pow n _ (by
              by_contra h0; have hg0 : g q hqd = 0 := by omega
              exact hg_dvd q hqd (hg0 ▸ dvd_zero q))
            have hq_gn : q ∣ g q hqd ^ n - 1 := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgn_pos, Nat.cast_pow, Nat.cast_one]
              have hag : (a : ZMod q) = (g q hqd : ZMod q) :=
                (ZMod.natCast_eq_natCast_iff _ _ q).mpr ha_mod_g
              rw [← hag]
              have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_xn
              simpa using hz
            exact hg_pow q hqd hq_gn
    · -- ¬ q ∣ M: q - 1 ∤ n, pick t with a + M * t ≡ g [MOD q]
      have hq2 : q ≠ 2 := fun h => hqM ((h ▸ (by decide : 2 ∣ 8)).trans h8_dvd_M)
      have hq_not_Sf : q ∉ Sf := by
        intro hqf
        have hmem : q ∈ Sall := Finset.mem_insert_of_mem (Finset.mem_union_left _ hqf)
        have h1 : q ∣ modOf q := by simp [modOf, hq2, hqf]
        exact hqM (h1.trans (Finset.dvd_prod_of_mem modOf hmem))
      have hndvd : ¬ (q - 1) ∣ n := by
        intro hd1
        by_cases hodd : n % 2 = 1
        · have hev : 2 ∣ q - 1 := by
            obtain ⟨r, hr⟩ := hq.odd_of_ne_two hq2; exact ⟨r, by omega⟩
          have : 2 ∣ n := hev.trans hd1
          omega
        · have hq3 : 3 ≤ q := by have := hq.two_le; omega
          have hqle : q ≤ n + 1 := by
            have := Nat.le_of_dvd hn hd1; omega
          exact hq_not_Sf (OMA.P_oeis_a309906_R1_H1.mem_S_fix_iff.mpr ⟨by omega, hq, hq3, hqle, hd1⟩)
      obtain ⟨gq, hgq_dvd, hgq_pow⟩ :=
        OMA.P_oeis_a309906_R1_H1.exists_not_dvd_pow_sub_one hq hndvd
      have : Fact q.Prime := ⟨hq⟩
      have hMq_ne : (M : ZMod q) ≠ 0 := by
        intro hz; exact hqM ((ZMod.natCast_eq_zero_iff M q).mp hz)
      let t_z : ZMod q := (M : ZMod q)⁻¹ * ((gq : ZMod q) - (a : ZMod q))
      let t : ℕ := t_z.val
      have ht_eq : ((a + M * t : ℕ) : ZMod q) = (gq : ZMod q) := by
        push_cast
        have htz : (t : ZMod q) = t_z := ZMod.natCast_zmod_val t_z
        rw [htz]
        dsimp [t_z]
        rw [← mul_assoc, mul_inv_cancel₀ hMq_ne, one_mul, add_sub_cancel]
      refine ⟨t, ?_, ?_⟩
      · intro hdiv
        have hz : ((a + M * t : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
        rw [ht_eq] at hz
        exact hgq_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      · intro d hd hdiv
        have hev_eq : ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) * (F d).eval (t : ℤ) =
            eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
          have := congrArg (Polynomial.eval (t : ℤ)) (hF d hd)
          simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_X] using this
        have hq_phi : (q : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) :=
          hev_eq ▸ dvd_mul_of_dvd_right hdiv _
        have hq_xn : (q : ℤ) ∣ ((a + M * t : ℕ) : ℤ) ^ n - 1 := by
          have hprod := congrArg (Polynomial.eval ((a + M * t : ℕ) : ℤ))
            (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
          simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one] at hprod
          rw [← hprod]
          exact hq_phi.trans (Finset.dvd_prod_of_mem _ hd)
        have hgn_pos : 1 ≤ gq ^ n := Nat.one_le_pow n _ (by
          by_contra h0; have hg0 : gq = 0 := by omega
          exact hgq_dvd (hg0 ▸ dvd_zero q))
        have hq_gn : q ∣ gq ^ n - 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgn_pos, Nat.cast_pow, Nat.cast_one, ← ht_eq]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_xn
          simpa using hz
        exact hgq_pow hq_gn
  · -- Condition 3: Factorization, coprimality to fixedPart n, pairwise coprimality
    intro t
    dsimp only
    let v : ℕ → ℕ := fun d => ((F d).eval (t : ℤ)).toNat
    have hv_eq : ∀ d ∈ n.divisors,
        ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) * (v d : ℤ) =
          eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
      intro d hd
      have hev_eq : ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) * (F d).eval (t : ℤ) =
          eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
        have := congrArg (Polynomial.eval (t : ℤ)) (hF d hd)
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X] at this
        exact this.trans (by push_cast; rfl)
      have hpos : 0 < eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) :=
        Polynomial.cyclotomic_pos' d (by exact_mod_cast (show 1 < a + M * t by omega))
      have hc_pos : (0 : ℤ) < ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) := by
        exact_mod_cast OMA.P_oeis_a309906_R1_H1.cDiv_pos n d
      have hF_nonneg : 0 ≤ (F d).eval (t : ℤ) := by nlinarith
      dsimp only [v]
      rw [Int.toNat_of_nonneg hF_nonneg, hev_eq]
    have hcop_fp : ∀ d ∈ n.divisors, (fixedPart n).Coprime (v d) := by
      intro d hd
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hq_gcd⟩ := Nat.exists_prime_and_dvd hne
      have hq_fp : q ∣ fixedPart n := hq_gcd.trans (Nat.gcd_dvd_left _ _)
      have hq_vd : q ∣ v d := hq_gcd.trans (Nat.gcd_dvd_right _ _)
      have hq_cases : q = 2 ∨ q ∈ Sf := by
        unfold fixedPart at hq_fp
        by_cases hodd : n % 2 = 1
        · rw [if_pos hodd] at hq_fp
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_fp)
        · rw [if_neg hodd] at hq_fp
          rcases hq.dvd_mul.mp hq_fp with hq2 | hqp
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2))
          · obtain ⟨p, hp, hqpp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqp
            have hpf : p ∈ Sf := by unfold Sf OMA.P_oeis_a309906_R1_H1.S_fix; rw [if_neg hodd]; exact hp
            have heq := (Nat.prime_dvd_prime_iff_eq hq
              (OMA.P_oeis_a309906_R1_H1.S_fix_prime hpf)).mp (hq.dvd_of_dvd_pow hqpp)
            exact Or.inr (heq ▸ hpf)
      rcases hq_cases with rfl | hqf
      · have h2pow : ((2 ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization 2) : ℕ) : ℤ) ∣
            ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (Nat.ordProj_dvd _ 2)
        have hmul : ((2 ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization 2 + 1) : ℕ) : ℤ) ∣
            eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
          rw [← hv_eq d hd, pow_succ, Nat.cast_mul]
          exact mul_dvd_mul h2pow (Int.ofNat_dvd.mpr hq_vd)
        exact (h2_exact t hd).2 hmul
      · have hqpow : ((q ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization q) : ℕ) : ℤ) ∣
            ((OMA.P_oeis_a309906_R1_H1.cDiv n d : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (Nat.ordProj_dvd _ q)
        have hmul : ((q ^ ((OMA.P_oeis_a309906_R1_H1.cDiv n d).factorization q + 1) : ℕ) : ℤ) ∣
            eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) := by
          rw [← hv_eq d hd, pow_succ, Nat.cast_mul]
          exact mul_dvd_mul hqpow (Int.ofNat_dvd.mpr hq_vd)
        exact (hSf_exact t hqf hd).2 hmul
    refine ⟨?_, hcop_fp, ?_⟩
    · -- Factorization identity
      have hcast : (((a + M * t) ^ n - 1 : ℕ) : ℤ) =
          ((fixedPart n * ∏ d ∈ n.divisors, v d : ℕ) : ℤ) := by
        have hpow_ge : 1 ≤ (a + M * t) ^ n := Nat.one_le_pow n _ (by omega)
        rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_one,
          ← OMA.P_oeis_a309906_R1_H1.prod_cDiv_eq_fixedPart hn,
          Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
        have hprod := congrArg (Polynomial.eval ((a + M * t : ℕ) : ℤ))
          (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one] at hprod
        rw [← hprod]
        exact Finset.prod_congr rfl fun d hd => (hv_eq d hd).symm
      exact_mod_cast hcast
    · -- Pairwise coprimality
      intro d hd e he hne
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hgcd
      obtain ⟨q, hq, hq_gcd⟩ := Nat.exists_prime_and_dvd hgcd
      have hq_d : q ∣ v d := hq_gcd.trans (Nat.gcd_dvd_left _ _)
      have hq_e : q ∣ v e := hq_gcd.trans (Nat.gcd_dvd_right _ _)
      have hq_phid : (q : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic d ℤ) :=
        hv_eq d hd ▸ dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hq_d) _
      have hq_phie : (q : ℤ) ∣ eval ((a + M * t : ℕ) : ℤ) (cyclotomic e ℤ) :=
        hv_eq e he ▸ dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hq_e) _
      have hqn : q ∣ n :=
        OMA.P_oeis_a309906_R1_H1.prime_dvd_n_of_dvd_two_cyclotomic hn hq hd he hne hq_phid hq_phie
      by_cases hq2 : q = 2
      · subst hq2
        have h2_fp : 2 ∣ fixedPart n := by
          unfold fixedPart
          split_ifs
          · exact dvd_refl 2
          · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        exact hq.not_dvd_one ((Nat.dvd_gcd h2_fp hq_d).trans (by rw [hcop_fp d hd]))
      · by_cases hqf : q ∈ Sf
        · have hq_fp : q ∣ fixedPart n := by
            have hodd_neg : ¬ n % 2 = 1 := by
              have := (OMA.P_oeis_a309906_R1_H1.mem_S_fix_iff.mp hqf).1; omega
            unfold fixedPart
            rw [if_neg hodd_neg]
            apply dvd_mul_of_dvd_right
            have hmem : q ∈ (Finset.Icc 3 (n + 1)).filter (fun p => p.Prime ∧ (p - 1) ∣ n) := by
              unfold Sf OMA.P_oeis_a309906_R1_H1.S_fix at hqf; rw [if_neg hodd_neg] at hqf; exact hqf
            exact (dvd_pow_self q (by omega)).trans (Finset.dvd_prod_of_mem _ hmem)
          exact hq.not_dvd_one ((Nat.dvd_gcd hq_fp hq_d).trans (by rw [hcop_fp d hd]))
        · have hqd : q ∈ Sd := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩, hq2, hqf⟩
          have hq_xn : (q : ℤ) ∣ ((a + M * t : ℕ) : ℤ) ^ n - 1 := by
            have hprod := congrArg (Polynomial.eval ((a + M * t : ℕ) : ℤ))
              (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
            simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_one] at hprod
            rw [← hprod]
            exact hq_phid.trans (Finset.dvd_prod_of_mem _ hd)
          have hgn_pos : 1 ≤ g q hqd ^ n := Nat.one_le_pow n _ (by
            by_contra h0; have hg0 : g q hqd = 0 := by omega
            exact hg_dvd q hqd (hg0 ▸ dvd_zero q))
          have hq_gn : q ∣ g q hqd ^ n - 1 := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgn_pos, Nat.cast_pow, Nat.cast_one]
            have hmod : ((a + M * t : ℕ) : ZMod q) = (g q hqd : ZMod q) :=
              (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hx_mod_Sd t hqd)
            rw [← hmod]
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_xn
            simpa using hz
          exact hg_pow q hqd hq_gn
