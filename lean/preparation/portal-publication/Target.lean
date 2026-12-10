import Mathlib

def hermanMiraftabProblem6Admissible (c : ℝ) : Prop :=
  0 < c ∧
    ∀ (G : Type) [Group G] [Fintype G] (a b : ℕ),
      0 < a → 0 < b →
      ((a * b : ℕ) : ℝ) ≤ c * Real.sqrt (Fintype.card G : ℝ) →
      ∃ S T : Finset G,
        S.card = a ∧ T.card = b ∧
          Set.InjOn (fun p : G × G => p.1 * p.2) (Set.prod (S : Set G) (T : Set G))

def wishpool_target_prop : Prop :=
  ∀ c : ℝ, hermanMiraftabProblem6Admissible c ↔ c ∈ Set.Ioo 0 2
