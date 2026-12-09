import Mathlib

open scoped BigOperators ComplexOrder Classical

/-- A table of real values indexed by a context and its string of binary outcomes. -/
abbrev HorodeckiRank.Behavior {k m : ℕ} (C : Fin k → List (Fin m)) :=
  (x : Fin k) → (Fin (C x).length → Bool) → ℝ

/-- Restrict a global binary assignment to an ordered context. -/
def HorodeckiRank.restrict {k m : ℕ} (C : Fin k → List (Fin m))
    (x : Fin k) (g : Fin m → Bool) : Fin (C x).length → Bool :=
  fun i => g ((C x).get i)

/-- Equation (2): every context table is a marginal of one global law. -/
def HorodeckiRank.NonContextual {k m : ℕ} (C : Fin k → List (Fin m))
    (N : HorodeckiRank.Behavior C) : Prop := by
  classical
  exact ∃ μ : (Fin m → Bool) → ℝ,
    (∀ g, 0 ≤ μ g) ∧
    (∑ g, μ g = 1) ∧
    (∀ x a, N x a = ∑ g with HorodeckiRank.restrict C x g = a, μ g)

/-- Equation (3): each context is covered by one model on all its outcomes. -/
def HorodeckiRank.coverSizes {k m : ℕ} (C : Fin k → List (Fin m))
    (P : HorodeckiRank.Behavior C) : Set ℕ :=
  {n | ∃ S : Finset (HorodeckiRank.Behavior C), S.card = n ∧
    (∀ N ∈ S, HorodeckiRank.NonContextual C N) ∧
    ∀ x, ∃ N ∈ S, ∀ a, N x a = P x a}

/-- Attainment and minimality of the cover cardinality. -/
def HorodeckiRank.IsRankOfContextuality {k m : ℕ} (C : Fin k → List (Fin m))
    (P : HorodeckiRank.Behavior C) (r : ℕ) : Prop :=
  IsLeast (HorodeckiRank.coverSizes C P) r

/-- Finite-dimensional Born rule for commuting dichotomic observables in each context. -/
def HorodeckiRank.IsQuantum {k m : ℕ} (C : Fin k → List (Fin m))
    (P : HorodeckiRank.Behavior C) : Prop :=
  ∃ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (O : Fin m → Matrix (Fin d) (Fin d) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (∀ v, (O v).IsHermitian ∧ O v * O v = 1) ∧
    (∀ x i j, Commute (O ((C x).get i)) (O ((C x).get j))) ∧
    (∀ x a, (P x a : ℂ) = (ρ *
      (List.ofFn fun i => (1 / 2 : ℂ) •
        (1 + (if a i then -1 else 1 : ℂ) • O ((C x).get i))).prod).trace)

/-- Section IX: construct a quantum behavior of non-power-of-two contextuality rank. -/
def wishpool_target_prop : Prop :=
  ∃ (m k : ℕ) (C : Fin k → List (Fin m)) (P : HorodeckiRank.Behavior C) (r : ℕ),
    0 < k ∧ (∀ x, (C x).Nodup ∧ 0 < (C x).length) ∧
    HorodeckiRank.IsQuantum C P ∧ HorodeckiRank.IsRankOfContextuality C P r ∧
    ∀ n : ℕ, r ≠ 2 ^ n
