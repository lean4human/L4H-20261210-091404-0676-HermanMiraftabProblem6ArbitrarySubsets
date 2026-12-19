import Mathlib
import Target

private lemma exists_unique_prod_of_le {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b)
    (hcard : (a * b) ^ 2 < 4 * Fintype.card G) :
    ∃ S T : Finset G,
      S.card = a ∧ T.card = b ∧
        Set.InjOn (fun p : G × G => p.1 * p.2) (Set.prod (S : Set G) (T : Set G)) := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb_le : b ≤ Fintype.card G := by
      by_contra hlt
      have hlt' : Fintype.card G + 1 ≤ b := by omega
      have hsq : (Fintype.card G + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hlt' 2
      have h1 : b ^ 2 < 4 * Fintype.card G := by simpa using hcard
      zify at hsq h1
      nlinarith [sq_nonneg ((Fintype.card G : ℤ) - 1)]
    obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (by simpa using hb_le : b ≤ (Finset.univ : Finset G).card)
    refine ⟨{1}, T, by simp, hTcard, ?_⟩
    rintro ⟨s₁, t₁⟩ ⟨hs₁, _⟩ ⟨s₂, t₂⟩ ⟨hs₂, _⟩ heq
    have hs₁' : s₁ = 1 := Finset.mem_singleton.mp hs₁
    have hs₂' : s₂ = 1 := Finset.mem_singleton.mp hs₂
    subst hs₁' hs₂'
    simp only [one_mul] at heq
    exact Prod.ext rfl heq
  · have ha2 : 2 ≤ a := by omega
    have ha_le : a ≤ Fintype.card G := by
      by_contra hlt
      have hlt' : Fintype.card G + 1 ≤ a := by omega
      have h1 : a ≤ a * b := Nat.le_mul_of_pos_right a hb
      have h2 : a ^ 2 ≤ (a * b) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : (Fintype.card G + 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hlt' 2
      zify at h2 h3 hcard
      nlinarith [sq_nonneg ((Fintype.card G : ℤ) - 1)]
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (by simpa using ha_le : a ≤ (Finset.univ : Finset G).card)
    let D : Finset G := insert (1 : G) (S.offDiag.image (fun p => p.1⁻¹ * p.2))
    have h1D : (1 : G) ∈ D := Finset.mem_insert_self _ _
    have hmemD : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁⁻¹ * s₂ ∈ D := by
      intro s₁ hs₁ s₂ hs₂
      by_cases heq : s₁ = s₂
      · subst heq
        simpa using h1D
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_offDiag.mpr ⟨hs₁, hs₂, heq⟩, rfl⟩)
    have hDcard : D.card ≤ a * (a - 1) + 1 := by
      have h1 : D.card ≤ (S.offDiag.image (fun p => p.1⁻¹ * p.2)).card + 1 := Finset.card_insert_le _ _
      have h2 : (S.offDiag.image (fun p => p.1⁻¹ * p.2)).card ≤ S.offDiag.card := Finset.card_image_le
      have h3 : S.offDiag.card = a * (a - 1) := by
        rw [Finset.offDiag_card, hScard]
        cases a with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega
    have hbound : (b - 1) * D.card < Fintype.card G := by
      have hpoly : 4 * ((b - 1) * (a * (a - 1) + 1)) < (a * b) ^ 2 := by
        have hza : (2 : ℤ) ≤ a := by exact_mod_cast ha2
        have hzb : (a : ℤ) ≤ b := by exact_mod_cast hle
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
        nlinarith [sq_nonneg ((a : ℤ) - 2), sq_nonneg ((b : ℤ) - a), sq_nonneg ((b : ℤ) - 2)]
      have hmul : (b - 1) * D.card ≤ (b - 1) * (a * (a - 1) + 1) := Nat.mul_le_mul_left _ hDcard
      omega
    have hbuild : ∀ k ≤ b, ∃ T : Finset G, T.card = k ∧
        Set.InjOn (fun p : G × G => p.1 * p.2) (Set.prod (S : Set G) (T : Set G)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨∅, rfl, ?_⟩
        rintro ⟨_, t⟩ ⟨_, ht⟩
        exact absurd ht (Finset.notMem_empty t)
      | succ k ih =>
        intro hkb
        obtain ⟨T, hTcard, hTinj⟩ := ih (by omega)
        let F : Finset G := T.biUnion (fun t => D.image (fun d => d * t))
        have hFcard : F.card ≤ k * D.card := by
          calc F.card ≤ ∑ t ∈ T, (D.image (fun d => d * t)).card := Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ T, D.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ = k * D.card := by simp [hTcard]
        have hFlt : F.card < (Finset.univ : Finset G).card := by
          have hk_le : k ≤ b - 1 := by omega
          have : k * D.card ≤ (b - 1) * D.card := Nat.mul_le_mul_right _ hk_le
          simpa [Finset.card_univ] using lt_of_le_of_lt (le_trans hFcard this) hbound
        obtain ⟨t', ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card hFlt
        have ht'_not_T : t' ∉ T := by
          intro ht'T
          apply ht'.2
          exact Finset.mem_biUnion.mpr ⟨t', ht'T, Finset.mem_image.mpr ⟨1, h1D, one_mul t'⟩⟩
        refine ⟨insert t' T, by rw [Finset.card_insert_of_notMem ht'_not_T, hTcard], ?_⟩
        rintro ⟨s₁, t₁⟩ ⟨hs₁, ht₁⟩ ⟨s₂, t₂⟩ ⟨hs₂, ht₂⟩ heq
        dsimp only at heq
        rcases Finset.mem_insert.mp ht₁ with rfl | ht₁' <;>
          rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
        · exact Prod.ext (mul_right_cancel heq) rfl
        · exfalso
          apply ht'.2
          have ht'eq : s₁⁻¹ * s₂ * t₂ = t₁ := by
            calc s₁⁻¹ * s₂ * t₂ = s₁⁻¹ * (s₂ * t₂) := by rw [mul_assoc]
              _ = s₁⁻¹ * (s₁ * t₁) := by rw [← heq]
              _ = t₁ := inv_mul_cancel_left s₁ t₁
          exact Finset.mem_biUnion.mpr ⟨t₂, ht₂', Finset.mem_image.mpr ⟨s₁⁻¹ * s₂, hmemD s₁ hs₁ s₂ hs₂, ht'eq⟩⟩
        · exfalso
          apply ht'.2
          have ht'eq : s₂⁻¹ * s₁ * t₁ = t₂ := by
            calc s₂⁻¹ * s₁ * t₁ = s₂⁻¹ * (s₁ * t₁) := by rw [mul_assoc]
              _ = s₂⁻¹ * (s₂ * t₂) := by rw [heq]
              _ = t₂ := inv_mul_cancel_left s₂ t₂
          exact Finset.mem_biUnion.mpr ⟨t₁, ht₁', Finset.mem_image.mpr ⟨s₂⁻¹ * s₁, hmemD s₂ hs₂ s₁ hs₁, ht'eq⟩⟩
        · exact hTinj ⟨hs₁, ht₁'⟩ ⟨hs₂, ht₂'⟩ heq
    obtain ⟨T, hTcard, hTinj⟩ := hbuild b le_rfl
    exact ⟨S, T, hScard, hTcard, hTinj⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro c
  constructor
  · intro hc
    refine ⟨hc.1, ?_⟩
    by_contra hlt
    have hge : 2 ≤ c := not_lt.mp hlt
    have hcard : ((2 * 1 : ℕ) : ℝ) ≤ c * Real.sqrt (Fintype.card Unit : ℝ) := by
      simpa using hge
    obtain ⟨S, -, hScard, -, -⟩ := hc.2 Unit 2 1 (by omega) (by omega) hcard
    have hle : S.card ≤ Fintype.card Unit := Finset.card_le_univ S
    simp [hScard] at hle
  · rintro ⟨hc0, hc2⟩
    refine ⟨hc0, ?_⟩
    intro G _ _ a b ha hb hab
    classical
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := G)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card G : ℝ) := Real.sqrt_pos.mpr hGpos
    have hlt_real : ((a * b : ℕ) : ℝ) < 2 * Real.sqrt (Fintype.card G : ℝ) :=
      lt_of_le_of_lt hab (mul_lt_mul_of_pos_right hc2 hsqrt_pos)
    have hsq_real : (((a * b) ^ 2 : ℕ) : ℝ) < (4 * Fintype.card G : ℕ) := by
      have h1 : (((a * b : ℕ) : ℝ)) ^ 2 < (2 * Real.sqrt (Fintype.card G : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (a * b)]
      have h2 : (2 * Real.sqrt (Fintype.card G : ℝ)) ^ 2 = 4 * (Fintype.card G : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hGpos.le]
        norm_num
      push_cast at h1 ⊢
      linarith
    have hcard : (a * b) ^ 2 < 4 * Fintype.card G := by exact_mod_cast hsq_real
    by_cases hle : a ≤ b
    · exact exists_unique_prod_of_le ha hb hle hcard
    · have hle' : b ≤ a := by omega
      have hcard' : (b * a) ^ 2 < 4 * Fintype.card G := by rwa [Nat.mul_comm]
      obtain ⟨S₀, T₀, hS₀, hT₀, hinj₀⟩ := exists_unique_prod_of_le hb ha hle' hcard'
      refine ⟨T₀.image (·⁻¹), S₀.image (·⁻¹), ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ inv_injective, hT₀]
      · rw [Finset.card_image_of_injective _ inv_injective, hS₀]
      · rintro ⟨s₁, t₁⟩ ⟨hs₁, ht₁⟩ ⟨s₂, t₂⟩ ⟨hs₂, ht₂⟩ heq
        rcases Finset.mem_image.mp hs₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp ht₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨u₂, hu₂, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨v₂, hv₂, rfl⟩
        have hmul : v₁ * u₁ = v₂ * u₂ := by
          apply inv_injective
          simpa [mul_inv_rev] using heq
        have hp := hinj₀ (x₁ := (v₁, u₁)) (x₂ := (v₂, u₂)) ⟨hv₁, hu₁⟩ ⟨hv₂, hu₂⟩ hmul
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rfl
