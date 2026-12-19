-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.QuantumContext.RankOfContextualityNonPowerTwo

open D5.S3.QuantumContext.RankOfContextualityNonPowerTwo

open private Product.C Product.Q Product.quantum Product.rank_three from
  D5.S3.QuantumContext.RankOfContextualityNonPowerTwo

private theorem nonContextual_iff {k m : ℕ} (C : Fin k → List (Fin m))
    (N : HorodeckiRank.Behavior C) :
    HorodeckiRank.NonContextual C N ↔ NonContextual C N := by
  unfold HorodeckiRank.NonContextual NonContextual
  constructor <;> rintro ⟨μ, hnonneg, hmass, hmarginal⟩ <;>
    refine ⟨μ, hnonneg, hmass, ?_⟩
  all_goals
    intro x a
    refine (hmarginal x a).trans ?_
    -- The fibers have the same members independently of how membership is decided.
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    apply Finset.ext
    intro g
    -- The two restriction maps have the same definition, so the fibers agree by `Iff.rfl`.
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl

private theorem coverSizes_eq {k m : ℕ} (C : Fin k → List (Fin m))
    (P : HorodeckiRank.Behavior C) :
    HorodeckiRank.coverSizes C P = coverSizes C P := by
  apply Set.ext
  intro n
  simp only [HorodeckiRank.coverSizes, coverSizes, Set.mem_setOf_eq, nonContextual_iff]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨18, 36, Product.C, Product.Q, 3, by decide, by decide, ?_, ?_, ?_⟩
  · simpa only [HorodeckiRank.IsQuantum, IsQuantum] using Product.quantum
  · unfold HorodeckiRank.IsRankOfContextuality
    rw [coverSizes_eq Product.C Product.Q]
    exact Product.rank_three
  · intro n h
    cases n with
    | zero => norm_num at h
    | succ n =>
      have he : Even (2 ^ (Nat.succ n)) := by
        refine ⟨2 ^ n, ?_⟩
        simp [pow_succ, Nat.mul_comm, two_mul]
      rcases he with ⟨k, hk⟩
      omega
