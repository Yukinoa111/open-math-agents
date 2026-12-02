import OMAReductions.R_oeis_a176187_R2

-- Step oeis-a176187.R2.H1: hypothesis H1 of reduction oeis-a176187.R2
-- Credit: @Yukinoa111

open Finset OMA.S_oeis_a176187
open scoped BigOperators

namespace OMA.P_oeis_a176187_R2_H1

private def wt (n : ℕ) : ℕ :=
  if n % 4 = 0 then n else if n % 2 = 0 then 2 * n else 4 * n

private theorem wt_eq_lcm (n : ℕ) : wt n = Nat.lcm 4 n := by
  unfold wt
  have hgcd : Nat.gcd 4 n = if n % 4 = 0 then 4 else if n % 2 = 0 then 2 else 1 := by
    have h4 : 4 ∣ n ↔ n % 4 = 0 := Nat.dvd_iff_mod_eq_zero
    have h2 : 2 ∣ n ↔ n % 2 = 0 := Nat.dvd_iff_mod_eq_zero
    split_ifs with h0 h1
    · exact Nat.gcd_eq_left (h4.mpr h0)
    · have h2d : 2 ∣ Nat.gcd 4 n := Nat.dvd_gcd (by decide) (h2.mpr h1)
      have hd4 : Nat.gcd 4 n ∣ 4 := Nat.gcd_dvd_left 4 n
      have hne4 : Nat.gcd 4 n ≠ 4 := fun heq => h0 (h4.mp (heq ▸ Nat.gcd_dvd_right 4 n))
      have hle := Nat.le_of_dvd (by decide) hd4
      have hge := Nat.le_of_dvd (by positivity) h2d
      obtain ⟨k, hk⟩ := h2d
      omega
    · have hnd2 : ¬ 2 ∣ Nat.gcd 4 n := fun h => h1 (h2.mp (h.trans (Nat.gcd_dvd_right 4 n)))
      have hd4 : Nat.gcd 4 n ∣ 4 := Nat.gcd_dvd_left 4 n
      have hle := Nat.le_of_dvd (by decide) hd4
      have hpos : 0 < Nat.gcd 4 n := Nat.gcd_pos_of_pos_left n (by decide)
      interval_cases g : Nat.gcd 4 n
      · rfl
      · exact absurd (by decide : 2 ∣ 2) hnd2
      · exact absurd hd4 (by decide)
      · exact absurd (by decide : 2 ∣ 4) hnd2
  have hmul := Nat.gcd_mul_lcm 4 n
  rw [hgcd] at hmul
  split_ifs at hmul ⊢ <;> omega

private theorem wt_mono_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : wt a ≤ wt b := by
  rw [wt_eq_lcm, wt_eq_lcm]
  have hdvd : Nat.lcm 4 a ∣ Nat.lcm 4 b :=
    Nat.lcm_dvd (Nat.dvd_lcm_left 4 b) (h.trans (Nat.dvd_lcm_right 4 b))
  exact Nat.le_of_dvd (Nat.lcm_pos (by decide) hb) hdvd

private theorem wt_le_of_two_dvd {x : ℕ} (h2 : 2 ∣ x) : wt x ≤ 2 * x := by
  unfold wt
  split_ifs <;> omega

private theorem wt_eq_of_four_dvd {x : ℕ} (h4 : 4 ∣ x) : wt x = x := by
  unfold wt
  rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp h4)]

private theorem two_dvd_totient_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    2 ∣ Nat.totient (p ^ e) := by
  rw [Nat.totient_prime_pow hp (by omega)]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _

private theorem lift_pow_mod {q a r k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (h1 : a ^ r ≡ 1 [MOD q]) :
    a ^ (q ^ (k - 1) * r) ≡ 1 [MOD q ^ k] := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h1
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hprev := ih hk1
      rw [Nat.add_sub_cancel] at hprev ⊢
      set A := a ^ (q ^ k * r)
      have hA_eq : a ^ (q ^ (k + 1) * r) = A ^ q := by
        dsimp [A]
        rw [← pow_mul]
        congr 1
        rw [pow_succ]
        ring
      rw [hA_eq]
      have hdiv_int : ((q ^ (k + 1) : ℕ) : ℤ) ∣ (A : ℤ) - 1 := by
        have hz := (ZMod.natCast_eq_natCast_iff A 1 (q ^ (k + 1))).mpr hprev
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hz]; simp
      obtain ⟨t, ht⟩ := hdiv_int
      have hA_int : (A : ℤ) = 1 + ((q ^ (k + 1) : ℕ) : ℤ) * t := by linarith
      have hAq_dvd : ((q ^ (k + 2) : ℕ) : ℤ) ∣ (A : ℤ) ^ q - 1 := by
        rw [hA_int, add_comm (1 : ℤ), add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          add_sub_cancel_right]
        apply Finset.dvd_sum
        intro j _
        cases j with
        | zero =>
          simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
          refine ⟨t, ?_⟩
          rw [pow_succ]
          push_cast; ring
        | succ j =>
          have hpow : q ^ (k + 2) ∣ (q ^ (k + 1)) ^ (j + 2) := by
            rw [← pow_mul]
            exact pow_dvd_pow q (by nlinarith)
          have hpow_z : ((q ^ (k + 2) : ℕ) : ℤ) ∣ (((q ^ (k + 1) : ℕ) : ℤ) * t) ^ (j + 2) := by
            rw [mul_pow]
            exact dvd_mul_of_dvd_left (by exact_mod_cast hpow) _
          exact dvd_mul_of_dvd_left hpow_z _
      have hz : ((A ^ q : ℕ) : ZMod (q ^ (k + 2))) = 1 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hAq_dvd
        push_cast at h0
        simpa [Nat.cast_pow] using sub_eq_zero.mp h0
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hz)

private theorem orderOf_two_dvd_totient_div_two_of_mod_eight {q e : ℕ} (hq : q.Prime)
    (hq8 : q % 8 = 1) (he : 1 ≤ e) :
    orderOf (2 : ZMod (q ^ e)) ∣ Nat.totient (q ^ e) / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hleg : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two hq2]
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq8, show q % 2 = 1 by omega]
  have heuler : (2 : ZMod q) ^ (q / 2) = 1 := by
    have h1 := legendreSym.eq_pow q (2 : ℤ)
    rw [hleg] at h1
    simpa using h1.symm
  have hdiv2 : q / 2 = (q - 1) / 2 := by omega
  have hmod1 : 2 ^ ((q - 1) / 2) ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [hdiv2] using heuler
  have hlift := lift_pow_mod hq he hmod1
  have htot_eq : q ^ (e - 1) * ((q - 1) / 2) = Nat.totient (q ^ e) / 2 := by
    rw [Nat.totient_prime_pow hq (by omega)]
    have h2 : 2 ∣ q - 1 := by omega
    obtain ⟨u, hu⟩ := h2
    rw [hu, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [show q ^ (e - 1) * (2 * u) = 2 * (q ^ (e - 1) * u) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [htot_eq] at hlift
  apply orderOf_dvd_of_pow_eq_one
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hlift
  simpa using hz

private theorem orderOf_two_dvd_lcm_totient {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    orderOf (2 : ZMod m) ∣
      m.primeFactors.lcm (fun p => Nat.totient (p ^ (m.factorization p))) := by
  let L := m.primeFactors.lcm (fun p => Nat.totient (p ^ (m.factorization p)))
  apply orderOf_dvd_of_pow_eq_one
  have hmod : 2 ^ L ≡ 1 [MOD m] := by
    have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm.ne'
    have hge : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hpp_dvd : ∀ p ∈ m.primeFactors, p ^ (m.factorization p) ∣ 2 ^ L - 1 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨k, hk⟩ := hodd; omega
      have hcop : Nat.Coprime 2 (p ^ (m.factorization p)) :=
        ((Nat.coprime_primes Nat.prime_two hpr).mpr hp2.symm).pow_right _
      have heuler : 2 ^ Nat.totient (p ^ (m.factorization p)) ≡ 1 [MOD p ^ (m.factorization p)] :=
        Nat.ModEq.pow_totient hcop
      have hL_dvd : Nat.totient (p ^ (m.factorization p)) ∣ L := Finset.dvd_lcm hp
      obtain ⟨k, hk⟩ := hL_dvd
      have hpow : 2 ^ L ≡ 1 [MOD p ^ (m.factorization p)] := by
        rw [hk, pow_mul]
        simpa using heuler.pow k
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one]
      simpa using sub_eq_zero.mpr hz
    have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        (∀ p ∈ s, p ^ (m.factorization p) ∣ 2 ^ L - 1) →
        (∏ p ∈ s, p ^ (m.factorization p)) ∣ 2 ^ L - 1 := by
      intro s hs hds
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha]
        have hcop : Nat.Coprime (a ^ (m.factorization a)) (∏ p ∈ s, p ^ (m.factorization p)) := by
          apply Nat.coprime_prod_right_iff.mpr
          intro p hp
          exact ((Nat.coprime_primes (hs a (mem_insert_self a s))
            (hs p (mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (hds a (mem_insert_self a s))
          (ih (fun p hp => hs p (mem_insert_of_mem hp)) (fun p hp => hds p (mem_insert_of_mem hp)))
    have hdvd : m ∣ 2 ^ L - 1 := by
      rw [← hprod]
      exact hprod_dvd m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hpp_dvd
    have hz : ((2 ^ L - 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one] at hz
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using sub_eq_zero.mp hz)
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa using hz

private theorem totient_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) :
    Nat.totient m = ∏ p ∈ m.primeFactors, Nat.totient (p ^ (m.factorization p)) := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  conv_lhs => rw [← hprod]
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Nat.totient (∏ p ∈ s, p ^ (m.factorization p)) =
        ∏ p ∈ s, Nat.totient (p ^ (m.factorization p)) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      have hcop : Nat.Coprime (a ^ (m.factorization a)) (∏ p ∈ s, p ^ (m.factorization p)) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p hp
        have ha_pr := hs a (mem_insert_self a s)
        have hp_pr := hs p (mem_insert_of_mem hp)
        exact ((Nat.coprime_primes ha_pr hp_pr).mpr (fun h => ha (h ▸ hp))).pow _ _
      rw [Nat.totient_mul hcop, ih fun p hp => hs p (mem_insert_of_mem hp)]
  exact hgen m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private theorem totient_le_sub_two_of_two_primeFactors {m : ℕ} (hm : 0 < m)
    (hcard : 2 ≤ m.primeFactors.card) :
    Nat.totient m ≤ m - 2 := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hplt : p < m := by
    by_contra hge
    have hle := Nat.le_of_dvd hm hpm
    have hpeq : p = m := by omega
    subst hpeq
    rw [hpr.primeFactors, card_singleton] at hcard
    omega
  rw [Nat.totient_eq_card_coprime]
  have hsub : (range m).filter (fun k => m.Coprime k) ⊆ ((range m).erase 0).erase p := by
    intro k hk
    obtain ⟨hr, hcop⟩ := mem_filter.mp hk
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hr⟩⟩
    · intro hkp
      rw [hkp] at hcop
      have : p ∣ Nat.gcd m p := Nat.dvd_gcd hpm dvd_rfl
      rw [Nat.Coprime] at hcop
      rw [hcop] at this
      exact hpr.not_dvd_one this
    · intro hk0; subst hk0
      have : m = 1 := by simpa [Nat.Coprime] using hcop
      have := hpr.two_le; omega
  have hle_card := card_le_card hsub
  have h0m : 0 ∈ range m := mem_range.mpr hm
  have hpm_er : p ∈ (range m).erase 0 := mem_erase.mpr ⟨hpr.ne_zero, mem_range.mpr hplt⟩
  rw [card_erase_of_mem hpm_er, card_erase_of_mem h0m, card_range] at hle_card
  omega

private theorem lcm_even_mul_pow_le_prod {S : Finset ℕ} (hS : S.Nonempty) (g : ℕ → ℕ)
    (hpos : ∀ p ∈ S, 0 < g p) (heven : ∀ p ∈ S, 2 ∣ g p) :
    2 ^ (S.card - 1) * S.lcm g ≤ ∏ p ∈ S, g p := by
  have hhalf_pos : S.lcm g = 2 * S.lcm (fun p => g p / 2) := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro p hp
      have h1 : g p / 2 ∣ S.lcm (fun q => g q / 2) := Finset.dvd_lcm hp
      have h2 := mul_dvd_mul_left 2 h1
      rwa [Nat.mul_div_cancel' (heven p hp)] at h2
    · obtain ⟨p0, hp0⟩ := hS
      have h2L : 2 ∣ S.lcm g := (heven p0 hp0).trans (Finset.dvd_lcm hp0)
      obtain ⟨u, hu⟩ := h2L
      rw [hu]
      apply mul_dvd_mul_left 2
      apply Finset.lcm_dvd
      intro p hp
      have hd : g p ∣ 2 * u := hu ▸ Finset.dvd_lcm hp
      rw [← Nat.mul_div_cancel' (heven p hp)] at hd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
  have hlcm_dvd_prod : S.lcm (fun p => g p / 2) ∣ ∏ p ∈ S, (g p / 2) :=
    Finset.lcm_dvd fun p hp => Finset.dvd_prod_of_mem (fun q => g q / 2) hp
  have hprod_eq : 2 ^ S.card * ∏ p ∈ S, (g p / 2) = ∏ p ∈ S, g p := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    exact Nat.mul_div_cancel' (heven p hp)
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hdvd : 2 ^ (S.card - 1) * S.lcm g ∣ ∏ p ∈ S, g p := by
    rw [hhalf_pos, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hcard_pos, ← hprod_eq]
    exact mul_dvd_mul_left _ hlcm_dvd_prod
  exact Nat.le_of_dvd (Finset.prod_pos hpos) hdvd

end OMA.P_oeis_a176187_R2_H1

theorem OMA.solution : OMA.R_oeis_a176187_R2.H1 := by
  intro n hn hgt
  change OMA.P_oeis_a176187_R2_H1.wt n < OMA.P_oeis_a176187_R2_H1.wt (f n) at hgt
  let m : ℕ := 2 * n + 1
  have hm_ge3 : 3 ≤ m := by dsimp [m]; omega
  have hm_pos : 0 < m := by omega
  have hm_odd : Odd m := ⟨n, rfl⟩
  let S := m.primeFactors
  have hS_ne : S.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hS_odd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    intro h2; subst h2
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
    omega
  have hS_fac_pos : ∀ p ∈ S, 1 ≤ m.factorization p := by
    intro p hp
    have hne : m.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp)
    omega
  have hS_even : ∀ p ∈ S, 2 ∣ Nat.totient (p ^ (m.factorization p)) := by
    intro p hp
    exact OMA.P_oeis_a176187_R2_H1.two_dvd_totient_odd_prime_pow
      (hS_odd p hp).1 (hS_odd p hp).2 (hS_fac_pos p hp)
  -- Split by the number of distinct prime factors of m = 2*n + 1
  rcases lt_trichotomy S.card 2 with hcard1 | hcard2 | hcard3
  · -- Case 1: S.card = 1, so m = q ^ e
    have hcard_eq1 : S.card = 1 := by
      have := Finset.card_pos.mpr hS_ne; omega
    obtain ⟨q, hSq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hqS : q ∈ S := by rw [hSq]; exact Finset.mem_singleton_self q
    have hq_pr : q.Prime := (hS_odd q hqS).1
    have hq2 : q ≠ 2 := (hS_odd q hqS).2
    let e := m.factorization q
    have he_pos : 0 < e := hS_fac_pos q hqS
    have hm_eq : m = q ^ e := by
      have hprod := Nat.prod_factorization_pow_eq_self hm_pos.ne'
      change ∏ p ∈ S, p ^ (m.factorization p) = m at hprod
      rw [hSq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have hfn_eq : f n = orderOf (2 : ZMod (q ^ e)) := by
      unfold f; change orderOf (2 : ZMod m) = _; rw [hm_eq]
    have htot_le : Nat.totient (q ^ e) ≤ 2 * n := by
      have := Nat.totient_le (q ^ e)
      have hne : Nat.totient (q ^ e) < q ^ e := Nat.totient_lt (q ^ e) (by omega)
      omega
    have htot_pos : 0 < Nat.totient (q ^ e) := Nat.totient_pos.mpr (pow_pos hq_pr.pos e)
    have hfn_dvd_tot : f n ∣ Nat.totient (q ^ e) := by
      have hdvd := OMA.P_oeis_a176187_R2_H1.orderOf_two_dvd_lcm_totient hm_pos hm_odd
      change f n ∣ S.lcm (fun p => Nat.totient (p ^ (m.factorization p))) at hdvd
      rw [hSq, Finset.lcm_singleton] at hdvd
      simpa using hdvd
    -- Rule out q % 8 = 1
    have hq8_ne : q % 8 ≠ 1 := by
      intro hq8
      have hhalf_dvd : f n ∣ Nat.totient (q ^ e) / 2 := by
        rw [hfn_eq]
        exact OMA.P_oeis_a176187_R2_H1.orderOf_two_dvd_totient_div_two_of_mod_eight hq_pr hq8 he_pos
      have h4_half : 4 ∣ Nat.totient (q ^ e) / 2 := by
        rw [Nat.totient_prime_pow hq_pr he_pos]
        have h8 : 8 ∣ q - 1 := by omega
        obtain ⟨u, hu⟩ := h8
        rw [hu, show q ^ (e - 1) * (8 * u) = 2 * (4 * (q ^ (e - 1) * u)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact dvd_mul_right 4 _
      have hhalf_pos : 0 < Nat.totient (q ^ e) / 2 := by
        have h2 : 2 ∣ Nat.totient (q ^ e) := hS_even q hqS
        omega
      have hwt_le : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ Nat.totient (q ^ e) / 2 := by
        calc
          OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ OMA.P_oeis_a176187_R2_H1.wt (Nat.totient (q ^ e) / 2) :=
            OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd hhalf_pos hhalf_dvd
          _ = Nat.totient (q ^ e) / 2 := OMA.P_oeis_a176187_R2_H1.wt_eq_of_four_dvd h4_half
      have hwt_n : n ≤ OMA.P_oeis_a176187_R2_H1.wt n := by
        unfold OMA.P_oeis_a176187_R2_H1.wt; split_ifs <;> omega
      omega
    -- Rule out Odd e
    have he_even : Even e := by
      by_contra hnot
      have he_odd : Odd e := Nat.not_even_iff_odd.mp hnot
      obtain ⟨t, ht⟩ := he_odd
      have hq_sq_mod8 : q ^ 2 % 8 = 1 := by
        have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq_pr.odd_of_ne_two hq2)
        have : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
        rw [sq, Nat.mul_mod]
        rcases this with h | h | h | h <;> simp [h]
      have hm_mod8 : m % 8 = q % 8 := by
        rw [hm_eq, ht, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hq_sq_mod8, one_pow,
          Nat.one_mod, one_mul, Nat.mod_mod]
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq_pr.odd_of_ne_two hq2)
      have hq_cases : q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
      rcases hq_cases with h3 | h5 | h7
      · -- q % 8 = 3: m % 8 = 3 so n is odd, wt n = 4 * n
        have hwt_n : OMA.P_oeis_a176187_R2_H1.wt n = 4 * n := by
          unfold OMA.P_oeis_a176187_R2_H1.wt; split_ifs <;> omega
        have hwt_f : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ 2 * Nat.totient (q ^ e) :=
          (OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd htot_pos hfn_dvd_tot).trans
            (OMA.P_oeis_a176187_R2_H1.wt_le_of_two_dvd (hS_even q hqS))
        omega
      · -- q % 8 = 5: m % 8 = 5 so n % 4 = 2, wt n = 2 * n, and 4 ∣ totient (q ^ e)
        have hwt_n : OMA.P_oeis_a176187_R2_H1.wt n = 2 * n := by
          unfold OMA.P_oeis_a176187_R2_H1.wt; split_ifs <;> omega
        have h4_tot : 4 ∣ Nat.totient (q ^ e) := by
          rw [Nat.totient_prime_pow hq_pr he_pos]
          exact dvd_mul_of_dvd_right (by omega : 4 ∣ q - 1) _
        have hwt_f : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ Nat.totient (q ^ e) := by
          calc
            OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ OMA.P_oeis_a176187_R2_H1.wt (Nat.totient (q ^ e)) :=
              OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd htot_pos hfn_dvd_tot
            _ = Nat.totient (q ^ e) := OMA.P_oeis_a176187_R2_H1.wt_eq_of_four_dvd h4_tot
        omega
      · -- q % 8 = 7: m % 8 = 7 so n is odd, wt n = 4 * n
        have hwt_n : OMA.P_oeis_a176187_R2_H1.wt n = 4 * n := by
          unfold OMA.P_oeis_a176187_R2_H1.wt; split_ifs <;> omega
        have hwt_f : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ 2 * Nat.totient (q ^ e) :=
          (OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd htot_pos hfn_dvd_tot).trans
            (OMA.P_oeis_a176187_R2_H1.wt_le_of_two_dvd (hS_even q hqS))
        omega
    exact Or.inl ⟨q, e, hq_pr, hq8_ne, he_pos, he_even, hm_eq⟩
  · -- Case 2: S.card = 2, so m = q^a * r^b
    let L := S.lcm (fun p => Nat.totient (p ^ (m.factorization p)))
    have hfn_dvd_L : f n ∣ L := OMA.P_oeis_a176187_R2_H1.orderOf_two_dvd_lcm_totient hm_pos hm_odd
    have hL_pos : 0 < L := by
      apply Nat.pos_of_ne_zero
      intro h0
      have h0' := Finset.lcm_eq_zero_iff.mp h0
      obtain ⟨p, hp, hpe⟩ := h0'
      exact (Nat.totient_pos.mpr (pow_pos (hS_odd p hp).1.pos _)).ne' hpe
    have h2_dvd_L : 2 ∣ L := by
      obtain ⟨p0, hp0⟩ := hS_ne
      exact (hS_even p0 hp0).trans (Finset.dvd_lcm hp0)
    have hL_le : 2 * L ≤ Nat.totient m := by
      have h1 := OMA.P_oeis_a176187_R2_H1.lcm_even_mul_pow_le_prod hS_ne
        (fun p => Nat.totient (p ^ (m.factorization p)))
        (fun p hp => Nat.totient_pos.mpr (pow_pos (hS_odd p hp).1.pos _)) hS_even
      rw [hcard2, ← OMA.P_oeis_a176187_R2_H1.totient_eq_prod_primeFactors hm_pos] at h1
      simpa using h1
    have htot_le : Nat.totient m ≤ 2 * n - 1 := by
      have hcard_m : 2 ≤ m.primeFactors.card := by change 2 ≤ S.card; omega
      have hsub := OMA.P_oeis_a176187_R2_H1.totient_le_sub_two_of_two_primeFactors hm_pos hcard_m
      have hm_val : m = 2 * n + 1 := rfl
      omega
    have hL_lt_n : L < n := by omega
    have hn4 : n % 4 = 0 := by
      by_contra hne0
      have hwt_n : 2 * n ≤ OMA.P_oeis_a176187_R2_H1.wt n := by
        unfold OMA.P_oeis_a176187_R2_H1.wt; split_ifs <;> omega
      have hwt_f : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ 2 * L :=
        (OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd hL_pos hfn_dvd_L).trans
          (OMA.P_oeis_a176187_R2_H1.wt_le_of_two_dvd h2_dvd_L)
      omega
    have h4_not_dvd_L : ¬ 4 ∣ L := by
      intro h4L
      have hwt_n : OMA.P_oeis_a176187_R2_H1.wt n = n := by
        unfold OMA.P_oeis_a176187_R2_H1.wt; rw [if_pos hn4]
      have hwt_f : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ L := by
        calc
          OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ OMA.P_oeis_a176187_R2_H1.wt L :=
            OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd hL_pos hfn_dvd_L
          _ = L := OMA.P_oeis_a176187_R2_H1.wt_eq_of_four_dvd h4L
      omega
    obtain ⟨q, r, hqr, hSqr⟩ := Finset.card_eq_two.mp hcard2
    have hqS : q ∈ S := by rw [hSqr]; simp
    have hrS : r ∈ S := by rw [hSqr]; simp
    have hq_pr := (hS_odd q hqS).1
    have hr_pr := (hS_odd r hrS).1
    have hq2 := (hS_odd q hqS).2
    have hr2 := (hS_odd r hrS).2
    have hq4 : q % 4 = 3 := by
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq_pr.odd_of_ne_two hq2)
      by_contra hne3
      have h4 : 4 ∣ q - 1 := by omega
      have h4t : 4 ∣ Nat.totient (q ^ (m.factorization q)) := by
        rw [Nat.totient_prime_pow hq_pr (hS_fac_pos q hqS)]
        exact dvd_mul_of_dvd_right h4 _
      exact h4_not_dvd_L (h4t.trans (Finset.dvd_lcm hqS))
    have hr4 : r % 4 = 3 := by
      have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hr_pr.odd_of_ne_two hr2)
      by_contra hne3
      have h4 : 4 ∣ r - 1 := by omega
      have h4t : 4 ∣ Nat.totient (r ^ (m.factorization r)) := by
        rw [Nat.totient_prime_pow hr_pr (hS_fac_pos r hrS)]
        exact dvd_mul_of_dvd_right h4 _
      exact h4_not_dvd_L (h4t.trans (Finset.dvd_lcm hrS))
    have hm_eq : m = q ^ (m.factorization q) * r ^ (m.factorization r) := by
      have hprod := Nat.prod_factorization_pow_eq_self hm_pos.ne'
      change ∏ p ∈ S, p ^ (m.factorization p) = m at hprod
      rw [hSqr, Finset.prod_pair hqr] at hprod
      exact hprod.symm
    exact Or.inr ⟨q, r, m.factorization q, m.factorization r, hq_pr, hr_pr, hqr, hq4, hr4,
      hS_fac_pos q hqS, hS_fac_pos r hrS, hn4, hm_eq⟩
  · -- Case 3: S.card ≥ 3 → impossible since wt (f n) ≤ 2 * L ≤ totient m / 2 < n ≤ wt n
    exfalso
    let L := S.lcm (fun p => Nat.totient (p ^ (m.factorization p)))
    have hfn_dvd_L : f n ∣ L := OMA.P_oeis_a176187_R2_H1.orderOf_two_dvd_lcm_totient hm_pos hm_odd
    have hL_pos : 0 < L := by
      apply Nat.pos_of_ne_zero
      intro h0
      obtain ⟨p, hp, hpe⟩ := Finset.lcm_eq_zero_iff.mp h0
      exact (Nat.totient_pos.mpr (pow_pos (hS_odd p hp).1.pos _)).ne' hpe
    have h2_dvd_L : 2 ∣ L := by
      obtain ⟨p0, hp0⟩ := hS_ne
      exact (hS_even p0 hp0).trans (Finset.dvd_lcm hp0)
    have hL_le : 4 * L ≤ Nat.totient m := by
      have h1 := OMA.P_oeis_a176187_R2_H1.lcm_even_mul_pow_le_prod hS_ne
        (fun p => Nat.totient (p ^ (m.factorization p)))
        (fun p hp => Nat.totient_pos.mpr (pow_pos (hS_odd p hp).1.pos _)) hS_even
      rw [← OMA.P_oeis_a176187_R2_H1.totient_eq_prod_primeFactors hm_pos] at h1
      have hpow : 4 ≤ 2 ^ (S.card - 1) := by
        have : 2 ^ 2 ≤ 2 ^ (S.card - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      exact (Nat.mul_le_mul_right L hpow).trans h1
    have htot_le : Nat.totient m ≤ 2 * n - 1 := by
      have hcard_m : 2 ≤ m.primeFactors.card := by change 2 ≤ S.card; omega
      have hsub := OMA.P_oeis_a176187_R2_H1.totient_le_sub_two_of_two_primeFactors hm_pos hcard_m
      have hm_val : m = 2 * n + 1 := rfl
      omega
    have hwt_f : OMA.P_oeis_a176187_R2_H1.wt (f n) ≤ 2 * L :=
      (OMA.P_oeis_a176187_R2_H1.wt_mono_of_dvd hL_pos hfn_dvd_L).trans
        (OMA.P_oeis_a176187_R2_H1.wt_le_of_two_dvd h2_dvd_L)
    have hwt_n : n ≤ OMA.P_oeis_a176187_R2_H1.wt n := by
      unfold OMA.P_oeis_a176187_R2_H1.wt; split_ifs <;> omega
    omega
