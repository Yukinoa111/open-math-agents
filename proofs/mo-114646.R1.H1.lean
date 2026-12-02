import OMAReductions.R_mo_114646_R1

-- Step mo-114646.R1.H1: hypothesis H1 of reduction mo-114646.R1
-- Credit: @Yukinoa111

open Finset OMA.S_mo_114646
open scoped BigOperators

namespace OMA.P_mo_114646_R1_H1

/-! ### Part 1: Any non-crossing diagonal set of an `n`-gon has cardinality at most `n - 3` -/

private theorem card_noncrossing_le :
    ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (ℕ × ℕ),
      (∀ d ∈ S, IsDiagonal n d) → (∀ d ∈ S, ∀ e ∈ S, ¬ Cross d e) → S.card ≤ n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn S hdiag hnc
    by_cases hne : S.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hne
      have hdab := hdiag (a, b) hab
      unfold IsDiagonal at hdab
      dsimp only at hdab
      have hge4 : 4 ≤ n := by omega
      let m1 : ℕ := b - a + 1
      let m2 : ℕ := n - (b - a) + 1
      have hm1_ge : 2 ≤ m1 := by dsimp [m1]; omega
      have hm1_lt : m1 < n := by dsimp [m1]; omega
      have hm2_ge : 2 ≤ m2 := by dsimp [m2]; omega
      have hm2_lt : m2 < n := by dsimp [m2]; omega
      let S_rest := S.erase (a, b)
      let S1 := S_rest.filter (fun d => a ≤ d.1 ∧ d.2 ≤ b)
      let S2 := S_rest.filter (fun d => ¬ (a ≤ d.1 ∧ d.2 ≤ b))
      have hcard_split : S.card = 1 + S1.card + S2.card := by
        have h1 : S.card = S_rest.card + 1 := (Finset.card_erase_add_one hab).symm
        have h2 := Finset.card_filter_add_card_filter_not (s := S_rest)
          (p := fun d : ℕ × ℕ => a ≤ d.1 ∧ d.2 ≤ b)
        dsimp [S1, S2]
        omega
      -- Inner polygon: map (x, y) ↦ (x - a, y - a)
      let f1 : ℕ × ℕ → ℕ × ℕ := fun d => (d.1 - a, d.2 - a)
      have hf1_inj : Set.InjOn f1 S1 := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have h1' := (mem_filter.mp h1).2
        have h2' := (mem_filter.mp h2).2
        dsimp [f1] at heq
        simp only [Prod.mk.injEq] at heq
        have hd1 := hdiag (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
        have hd2 := hdiag (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
        unfold IsDiagonal at hd1 hd2
        ext <;> dsimp only <;> omega
      have hS1_diag : ∀ d ∈ S1.image f1, IsDiagonal m1 d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
        obtain ⟨hmem, hax, hyb⟩ := mem_filter.mp hxy
        have hne_ab : (x, y) ≠ (a, b) := (mem_erase.mp hmem).1
        have hdx := hdiag (x, y) (mem_of_mem_erase hmem)
        unfold IsDiagonal at hdx ⊢
        dsimp only [f1, m1] at hdx ⊢
        refine ⟨by omega, by omega, by omega, ?_⟩
        rintro ⟨h1, h2⟩
        apply hne_ab
        ext <;> dsimp only <;> omega
      have hS1_nc : ∀ d ∈ S1.image f1, ∀ e ∈ S1.image f1, ¬ Cross d e := by
        intro d hd e he
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have h1' := mem_filter.mp h1
        have h2' := mem_filter.mp h2
        have hnc' := hnc (x1, y1) (mem_of_mem_erase h1'.1) (x2, y2) (mem_of_mem_erase h2'.1)
        have hd1 := hdiag (x1, y1) (mem_of_mem_erase h1'.1)
        have hd2 := hdiag (x2, y2) (mem_of_mem_erase h2'.1)
        unfold IsDiagonal at hd1 hd2
        unfold Cross at hnc' ⊢
        dsimp only [f1] at *
        omega
      have hS1_le : S1.card ≤ m1 - 3 := by
        rw [← card_image_of_injOn hf1_inj]
        exact ih m1 hm1_lt hm1_ge (S1.image f1) hS1_diag hS1_nc
      -- Outer polygon: collapse v = if v ≤ a then v else v - (b - a - 1)
      let col : ℕ → ℕ := fun v => if v ≤ a then v else v - (b - a - 1)
      let f2 : ℕ × ℕ → ℕ × ℕ := fun d => (col d.1, col d.2)
      have hS2_out : ∀ d ∈ S2, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hmem, hnot⟩ := mem_filter.mp hxy
        have hdx := hdiag (x, y) (mem_of_mem_erase hmem)
        have hnc' := hnc (a, b) hab (x, y) (mem_of_mem_erase hmem)
        unfold IsDiagonal at hdx
        unfold Cross at hnc'
        dsimp only at hdx hnc' hnot ⊢
        omega
      have hcol_lt : ∀ {u v : ℕ}, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) → (col u < col v ↔ u < v) := by
        intro u v hu hv
        dsimp only [col]
        split_ifs <;> omega
      have hf2_inj : Set.InjOn f2 S2 := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have ho1 := hS2_out (x1, y1) h1
        have ho2 := hS2_out (x2, y2) h2
        dsimp only [f2, col] at heq
        simp only [Prod.mk.injEq] at heq
        ext <;> dsimp only
        · split_ifs at heq <;> omega
        · split_ifs at heq <;> omega
      have hS2_diag : ∀ d ∈ S2.image f2, IsDiagonal m2 d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
        have ho := hS2_out (x, y) hxy
        obtain ⟨hmem, hnot⟩ := mem_filter.mp hxy
        have hne_ab : (x, y) ≠ (a, b) := (mem_erase.mp hmem).1
        have hdx := hdiag (x, y) (mem_of_mem_erase hmem)
        unfold IsDiagonal at hdx ⊢
        dsimp only [f2, col, m2] at hdx ⊢
        split_ifs
        · refine ⟨by omega, by omega, by omega, ?_⟩; omega
        · refine ⟨by omega, by omega, ?_, ?_⟩
          · intro h1; apply hne_ab; ext <;> dsimp only <;> omega
          · rintro ⟨h1, h2⟩; omega
        · omega
        · refine ⟨by omega, by omega, by omega, ?_⟩; omega
      have hS2_nc : ∀ d ∈ S2.image f2, ∀ e ∈ S2.image f2, ¬ Cross d e := by
        intro d hd e he
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have ho1 := hS2_out (x1, y1) h1
        have ho2 := hS2_out (x2, y2) h2
        have hnc' := hnc (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
          (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
        unfold Cross at hnc' ⊢
        dsimp only [f2] at *
        rw [hcol_lt ho1.1 ho2.1, hcol_lt ho2.1 ho1.2, hcol_lt ho1.2 ho2.2,
          hcol_lt ho2.1 ho1.1, hcol_lt ho1.1 ho2.2, hcol_lt ho2.2 ho1.2]
        exact hnc'
      have hS2_le : S2.card ≤ m2 - 3 := by
        rw [← card_image_of_injOn hf2_inj]
        exact ih m2 hm2_lt hm2_ge (S2.image f2) hS2_diag hS2_nc
      dsimp only [m1, m2] at hS1_le hS2_le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _

private theorem mem_of_not_cross {n : ℕ} (hn : 2 ≤ n) {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) {e : ℕ × ℕ} (he : IsDiagonal n e)
    (hnc : ∀ d ∈ T, ¬ Cross d e) : e ∈ T := by
  by_contra hnot
  have hdiag : ∀ d ∈ insert e T, IsDiagonal n d := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hdT
    · exact he
    · exact hT.2.1 d hdT
  have hnc_ins : ∀ d ∈ insert e T, ∀ f ∈ insert e T, ¬ Cross d f := by
    intro d hd f hf
    rcases mem_insert.mp hd with rfl | hdT <;> rcases mem_insert.mp hf with rfl | hfT
    · unfold Cross; omega
    · have := hnc f hfT; unfold Cross at this ⊢; omega
    · exact hnc d hdT
    · exact hT.2.2 d hdT f hfT
  have hle := card_noncrossing_le n hn (insert e T) hdiag hnc_ins
  rw [card_insert_of_notMem hnot, hT.1] at hle
  omega

/-! ### Part 2: Apex decomposition along the base edge `(0, n - 1)` -/

private def apex (T : Finset (ℕ × ℕ)) : ℕ :=
  let zeros := T.filter (fun d => d.1 = 0)
  if h : zeros.Nonempty then (zeros.image Prod.snd).max' (h.image _) else 1

private def leftPart (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun d => d.2 ≤ k ∧ d ≠ (0, k))

private def rightPart (n k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))).image (fun d => (d.1 - k, d.2 - k))

private def reconstruct (n k : ℕ) (L R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  L ∪ R.image (fun d => (d.1 + k, d.2 + k)) ∪
    (if 2 ≤ k then {(0, k)} else ∅) ∪ (if k ≤ n - 3 then {(k, n - 1)} else ∅)

private theorem apex_props {n : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T) :
    let k := apex T
    1 ≤ k ∧ k ≤ n - 2 ∧
    (2 ≤ k → (0, k) ∈ T) ∧
    (k ≤ n - 3 → (k, n - 1) ∈ T) ∧
    IsTriangulation (k + 1) (leftPart k T) ∧
    IsTriangulation (n - k) (rightPart n k T) ∧
    reconstruct n k (leftPart k T) (rightPart n k T) = T := by
  let zeros := T.filter (fun d => d.1 = 0)
  let k := apex T
  have hk_range_and_0k : 1 ≤ k ∧ k ≤ n - 2 ∧ (2 ≤ k → (0, k) ∈ T) ∧
      ∀ b : ℕ, (0, b) ∈ T → b ≤ k := by
    by_cases hne : zeros.Nonempty
    · have hk_def : k = (zeros.image Prod.snd).max' (hne.image _) := by
        dsimp [k, apex, zeros]; rw [dif_pos hne]
      have hmem_img : k ∈ zeros.image Prod.snd := hk_def ▸ Finset.max'_mem _ _
      obtain ⟨⟨a, b⟩, hab, hbk⟩ := mem_image.mp hmem_img
      obtain ⟨habT, ha0⟩ := mem_filter.mp hab
      dsimp only at ha0 hbk
      subst ha0
      have hdb := hT.2.1 (0, b) habT
      unfold IsDiagonal at hdb
      dsimp only at hdb
      refine ⟨by omega, by omega, fun _ => hbk ▸ habT, fun b' hb' => ?_⟩
      have hm' : b' ∈ zeros.image Prod.snd :=
        mem_image.mpr ⟨(0, b'), mem_filter.mpr ⟨hb', rfl⟩, rfl⟩
      rw [hk_def]
      exact Finset.le_max' _ b' hm'
    · have hk_def : k = 1 := by dsimp [k, apex, zeros]; rw [dif_neg hne]
      refine ⟨by omega, by omega, fun h => by omega, fun b' hb' => ?_⟩
      exfalso
      exact hne ⟨(0, b'), mem_filter.mpr ⟨hb', rfl⟩⟩
  obtain ⟨hk1, hkn2, h0k, hmax⟩ := hk_range_and_0k
  have hkn1 : k ≤ n - 3 → (k, n - 1) ∈ T := by
    intro hkle
    apply mem_of_not_cross (by omega) hT
    · unfold IsDiagonal; dsimp only; omega
    · intro ⟨x, y⟩ hxy
      have hdxy := hT.2.1 (x, y) hxy
      unfold IsDiagonal at hdxy
      unfold Cross
      dsimp only at hdxy ⊢
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · by_cases hx0 : x = 0
        · subst hx0
          have := hmax y hxy
          omega
        · have hk2 : 2 ≤ k := by omega
          have hnc := hT.2.2 (0, k) (h0k hk2) (x, y) hxy
          unfold Cross at hnc
          dsimp only at hnc
          omega
      · omega
  -- Every diagonal d ∈ T is one of (0, k), (k, n - 1), leftPart, or rightPart_pre
  have htrich : ∀ d ∈ T, d = (0, k) ∨ d = (k, n - 1) ∨
      (d.2 ≤ k ∧ d ≠ (0, k)) ∨ (k ≤ d.1 ∧ d ≠ (k, n - 1)) := by
    intro ⟨x, y⟩ hxy
    have hdxy := hT.2.1 (x, y) hxy
    unfold IsDiagonal at hdxy
    dsimp only at hdxy ⊢
    by_cases hyk : y ≤ k
    · by_cases heq : (x, y) = (0, k)
      · exact Or.inl heq
      · exact Or.inr (Or.inr (Or.inl ⟨hyk, heq⟩))
    · by_cases hkx : k ≤ x
      · by_cases heq : (x, y) = (k, n - 1)
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr (Or.inr ⟨hkx, heq⟩))
      · -- Impossible: x < k < y
        exfalso
        by_cases hx0 : x = 0
        · subst hx0
          have := hmax y hxy
          omega
        · have hk2 : 2 ≤ k := by omega
          have hnc := hT.2.2 (0, k) (h0k hk2) (x, y) hxy
          unfold Cross at hnc
          dsimp only at hnc
          omega
  -- Diagonal and non-crossing properties of leftPart and rightPart
  have hL_diag : ∀ d ∈ leftPart k T, IsDiagonal (k + 1) d := by
    intro ⟨x, y⟩ hxy
    obtain ⟨hmem, hyk, hne0k⟩ := mem_filter.mp hxy
    have hd := hT.2.1 (x, y) hmem
    unfold IsDiagonal at hd ⊢
    dsimp only at hd hyk ⊢
    refine ⟨hd.1, by omega, hd.2.2.1, ?_⟩
    rintro ⟨h1, h2⟩
    apply hne0k
    ext <;> dsimp only <;> omega
  have hL_nc : ∀ d ∈ leftPart k T, ∀ e ∈ leftPart k T, ¬ Cross d e :=
    fun d hd e he => hT.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
  let Rpre := T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))
  have hR_inj : Set.InjOn (fun d : ℕ × ℕ => (d.1 - k, d.2 - k)) Rpre := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have hk1' := (mem_filter.mp h1).2.1
    have hk2' := (mem_filter.mp h2).2.1
    have hd1 := hT.2.1 (x1, y1) (mem_filter.mp h1).1
    have hd2 := hT.2.1 (x2, y2) (mem_filter.mp h2).1
    unfold IsDiagonal at hd1 hd2
    simp only [Prod.mk.injEq] at heq
    ext <;> dsimp only <;> omega
  have hR_diag : ∀ d ∈ rightPart n k T, IsDiagonal (n - k) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hmem, hkx, hnekn⟩ := mem_filter.mp hxy
    have hdx := hT.2.1 (x, y) hmem
    unfold IsDiagonal at hdx ⊢
    dsimp only at hdx hkx ⊢
    refine ⟨by omega, by omega, by omega, ?_⟩
    rintro ⟨h1, h2⟩
    apply hnekn
    ext <;> dsimp only <;> omega
  have hR_nc : ∀ d ∈ rightPart n k T, ∀ e ∈ rightPart n k T, ¬ Cross d e := by
    intro d hd e he
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have hk1' := (mem_filter.mp h1).2.1
    have hk2' := (mem_filter.mp h2).2.1
    have hd1 := hT.2.1 (x1, y1) (mem_filter.mp h1).1
    have hd2 := hT.2.1 (x2, y2) (mem_filter.mp h2).1
    have hnc := hT.2.2 (x1, y1) (mem_filter.mp h1).1 (x2, y2) (mem_filter.mp h2).1
    unfold IsDiagonal at hd1 hd2
    unfold Cross at hnc ⊢
    dsimp only at *
    omega
  -- Reconstruct equality
  have hrec : reconstruct n k (leftPart k T) (rightPart n k T) = T := by
    ext ⟨x, y⟩
    simp only [reconstruct, mem_union, mem_image, rightPart, leftPart, mem_filter]
    constructor
    · rintro (((⟨hmem, _, _⟩ | ⟨⟨u, v⟩, ⟨⟨⟨a', b'⟩, ⟨hmem, hka', _⟩, hsub⟩, hadd⟩⟩) | h0k') | hkn')
      · exact hmem
      · have hda := hT.2.1 (a', b') hmem
        unfold IsDiagonal at hda
        simp only [Prod.mk.injEq] at hsub hadd
        have hx : a' = x := by omega
        have hy : b' = y := by omega
        subst hx; subst hy; exact hmem
      · split_ifs at h0k' with hk2
        · rw [mem_singleton.mp h0k']; exact h0k hk2
        · simp at h0k'
      · split_ifs at hkn' with hkle
        · rw [mem_singleton.mp hkn']; exact hkn1 hkle
        · simp at hkn'
    · intro hxy
      rcases htrich (x, y) hxy with h1 | h2 | h3 | h4
      · left; right
        have hd := hT.2.1 (x, y) hxy
        unfold IsDiagonal at hd
        simp only [Prod.mk.injEq] at h1
        have hk2 : 2 ≤ k := by omega
        rw [if_pos hk2, mem_singleton]
        ext <;> dsimp only <;> omega
      · right
        have hd := hT.2.1 (x, y) hxy
        unfold IsDiagonal at hd
        simp only [Prod.mk.injEq] at h2
        have hkle : k ≤ n - 3 := by omega
        rw [if_pos hkle, mem_singleton]
        ext <;> dsimp only <;> omega
      · left; left; left; exact ⟨hxy, h3⟩
      · left; left; right
        have hd := hT.2.1 (x, y) hxy
        unfold IsDiagonal at hd
        refine ⟨(x - k, y - k), ⟨(x, y), ⟨hxy, h4⟩, rfl⟩, ?_⟩
        ext <;> dsimp only <;> omega
  -- Exact cardinalities via card_noncrossing_le + union upper bound
  have hL_le : (leftPart k T).card ≤ (k + 1) - 3 :=
    card_noncrossing_le (k + 1) (by omega) (leftPart k T) hL_diag hL_nc
  have hR_le : (rightPart n k T).card ≤ (n - k) - 3 :=
    card_noncrossing_le (n - k) (by omega) (rightPart n k T) hR_diag hR_nc
  have hT_le : T.card ≤ (leftPart k T).card + (rightPart n k T).card +
      (if 2 ≤ k then 1 else 0) + (if k ≤ n - 3 then 1 else 0) := by
    conv_lhs => rw [← hrec]
    unfold reconstruct
    calc
      (leftPart k T ∪ (rightPart n k T).image (fun d => (d.1 + k, d.2 + k)) ∪
          (if 2 ≤ k then {(0, k)} else ∅) ∪ (if k ≤ n - 3 then {(k, n - 1)} else ∅)).card
        ≤ (leftPart k T ∪ (rightPart n k T).image (fun d => (d.1 + k, d.2 + k)) ∪
            (if 2 ≤ k then {(0, k)} else ∅)).card +
            (if k ≤ n - 3 then ({(k, n - 1)} : Finset (ℕ × ℕ)) else ∅).card := card_union_le _ _
      _ ≤ (leftPart k T ∪ (rightPart n k T).image (fun d => (d.1 + k, d.2 + k))).card +
            (if 2 ≤ k then ({(0, k)} : Finset (ℕ × ℕ)) else ∅).card +
            (if k ≤ n - 3 then ({(k, n - 1)} : Finset (ℕ × ℕ)) else ∅).card := by
          gcongr; exact card_union_le _ _
      _ ≤ (leftPart k T).card + ((rightPart n k T).image (fun d => (d.1 + k, d.2 + k))).card +
            (if 2 ≤ k then ({(0, k)} : Finset (ℕ × ℕ)) else ∅).card +
            (if k ≤ n - 3 then ({(k, n - 1)} : Finset (ℕ × ℕ)) else ∅).card := by
          gcongr; exact card_union_le _ _
      _ ≤ (leftPart k T).card + (rightPart n k T).card +
            (if 2 ≤ k then 1 else 0) + (if k ≤ n - 3 then 1 else 0) := by
          have hc1 := card_image_le (s := rightPart n k T) (f := fun d : ℕ × ℕ => (d.1 + k, d.2 + k))
          have hc2 : (if 2 ≤ k then ({(0, k)} : Finset (ℕ × ℕ)) else ∅).card = if 2 ≤ k then 1 else 0 := by
            split_ifs <;> simp
          have hc3 : (if k ≤ n - 3 then ({(k, n - 1)} : Finset (ℕ × ℕ)) else ∅).card =
              if k ≤ n - 3 then 1 else 0 := by
            split_ifs <;> simp
          omega
  have hT_eq := hT.1
  have hL_card : (leftPart k T).card = (k + 1) - 3 := by
    split_ifs at hT_le <;> omega
  have hR_card : (rightPart n k T).card = (n - k) - 3 := by
    split_ifs at hT_le <;> omega
  exact ⟨hk1, hkn2, h0k, hkn1, ⟨hL_card, hL_diag, hL_nc⟩, ⟨hR_card, hR_diag, hR_nc⟩, hrec⟩

/-! ### Part 3: Strong induction giving the Catalan upper bound -/

private theorem catalan_bound :
    ∀ n : ℕ, 2 ≤ n → ∀ A : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ A, IsTriangulation n T) → A.card ≤ catalan (n - 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A hA
    by_cases h4 : 4 ≤ n
    · -- Split A by k = apex T ∈ Icc 1 (n - 2)
      have hmaps : ∀ T ∈ A, apex T ∈ Icc 1 (n - 2) := by
        intro T hT
        have hp := apex_props h4 (hA T hT)
        exact mem_Icc.mpr ⟨hp.1, hp.2.1⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfiber : ∀ k ∈ Icc 1 (n - 2),
          (A.filter (fun T => apex T = k)).card ≤ catalan (k - 1) * catalan (n - k - 2) := by
        intro k hk
        obtain ⟨hk1, hkn2⟩ := mem_Icc.mp hk
        let Ak := A.filter (fun T => apex T = k)
        let Lk := Ak.image (leftPart k)
        let Rk := Ak.image (rightPart n k)
        have hLk_tri : ∀ U ∈ Lk, IsTriangulation (k + 1) U := by
          intro U hU
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
          obtain ⟨hTA, hTk⟩ := mem_filter.mp hT
          have hp := apex_props h4 (hA T hTA)
          rw [hTk] at hp
          exact hp.2.2.2.2.1
        have hRk_tri : ∀ V ∈ Rk, IsTriangulation (n - k) V := by
          intro V hV
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hV
          obtain ⟨hTA, hTk⟩ := mem_filter.mp hT
          have hp := apex_props h4 (hA T hTA)
          rw [hTk] at hp
          exact hp.2.2.2.2.2.1
        have hLk_le : Lk.card ≤ catalan (k - 1) := by
          have := ih (k + 1) (by omega) (by omega) Lk hLk_tri
          simpa [show k + 1 - 2 = k - 1 by omega] using this
        have hRk_le : Rk.card ≤ catalan (n - k - 2) :=
          ih (n - k) (by omega) (by omega) Rk hRk_tri
        have hinj : Set.InjOn (fun T => (leftPart k T, rightPart n k T)) Ak := by
          intro T1 h1 T2 h2 heq
          obtain ⟨hT1A, hT1k⟩ := mem_filter.mp h1
          obtain ⟨hT2A, hT2k⟩ := mem_filter.mp h2
          have hp1 := apex_props h4 (hA T1 hT1A)
          have hp2 := apex_props h4 (hA T2 hT2A)
          rw [hT1k] at hp1
          rw [hT2k] at hp2
          simp only [Prod.mk.injEq] at heq
          rw [← hp1.2.2.2.2.2.2, ← hp2.2.2.2.2.2.2, heq.1, heq.2]
        have hsub : Ak.image (fun T => (leftPart k T, rightPart n k T)) ⊆ Lk ×ˢ Rk := by
          intro p hp
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
          exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
        calc
          Ak.card = (Ak.image (fun T => (leftPart k T, rightPart n k T))).card :=
            (card_image_of_injOn hinj).symm
          _ ≤ (Lk ×ˢ Rk).card := card_le_card hsub
          _ = Lk.card * Rk.card := card_product Lk Rk
          _ ≤ catalan (k - 1) * catalan (n - k - 2) := Nat.mul_le_mul hLk_le hRk_le
      calc
        ∑ k ∈ Icc 1 (n - 2), (A.filter (fun T => apex T = k)).card
          ≤ ∑ k ∈ Icc 1 (n - 2), catalan (k - 1) * catalan (n - k - 2) :=
            Finset.sum_le_sum hfiber
        _ = ∑ j ∈ range (n - 2), catalan j * catalan (n - 3 - j) := by
            refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; obtain ⟨h1, h2⟩ := mem_Icc.mp hk; exact mem_range.mpr (by omega)
            · intro a ha b hb h
              obtain ⟨ha1, _⟩ := mem_Icc.mp ha; obtain ⟨hb1, _⟩ := mem_Icc.mp hb
              dsimp only at h; omega
            · intro j hj; have := mem_range.mp hj
              exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
            · intro k hk; obtain ⟨h1, h2⟩ := mem_Icc.mp hk
              congr 1; congr 1; omega
        _ = catalan (n - 2) := by
            have hcat := catalan_succ (n - 3)
            rw [Fin.sum_univ_eq_sum_range (fun j => catalan j * catalan (n - 3 - j)) (n - 3 + 1),
              show n - 3 + 1 = n - 2 by omega] at hcat
            exact hcat.symm
    · -- Base cases n = 2 and n = 3: every triangulation is ∅
      have hsub : A ⊆ {∅} := by
        intro T hT
        have hcard : T.card = 0 := by have := (hA T hT).1; omega
        exact mem_singleton.mpr (Finset.card_eq_zero.mp hcard)
      have hle : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
      have hcat : catalan (n - 2) = 1 := by
        have : n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl <;> simp [catalan_zero, catalan_one]
      omega

end OMA.P_mo_114646_R1_H1

theorem OMA.solution : OMA.R_mo_114646_R1.H1 :=
  fun n hn A hA => OMA.P_mo_114646_R1_H1.catalan_bound n (by omega) A hA
