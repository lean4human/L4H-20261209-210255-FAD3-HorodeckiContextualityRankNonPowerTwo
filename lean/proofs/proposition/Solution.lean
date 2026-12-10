-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.QuantumContext.RankOfContextualityNonPowerTwo

open D5.S3.QuantumContext.RankOfContextualityNonPowerTwo

open private Product.C Product.Q Product.quantum Product.rank_three from
  D5.S3.QuantumContext.RankOfContextualityNonPowerTwo

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨18, 36, Product.C, Product.Q, 3, by decide, by decide, ?_, ?_, ?_⟩
  · simpa only [HorodeckiRank.IsQuantum, IsQuantum] using Product.quantum
  · simpa only [HorodeckiRank.IsRankOfContextuality, IsRankOfContextuality,
      HorodeckiRank.coverSizes, coverSizes, HorodeckiRank.NonContextual, NonContextual,
      HorodeckiRank.restrict, restrict] using Product.rank_three
  · intro n h
    cases n with
    | zero => norm_num at h
    | succ n =>
      have he : Even (2 ^ (Nat.succ n)) := by
        refine ⟨2 ^ n, ?_⟩
        simp [pow_succ, Nat.mul_comm, two_mul]
      rcases he with ⟨k, hk⟩
      omega
