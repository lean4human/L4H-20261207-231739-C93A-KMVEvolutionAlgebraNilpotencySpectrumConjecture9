-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.NilpotencySpectrumRefutation

open D5.S3.QuadraticForms.EvolutionAlgebras

private theorem ordinaryPower_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (m : ℕ) :
    NilpotencySpectrum.ordinaryPower μ m = NilpotencySpectrumRefutation.ordinaryPower μ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | (_ | n)
    · rw [NilpotencySpectrum.ordinaryPower, NilpotencySpectrumRefutation.ordinaryPower]
    · rw [NilpotencySpectrum.ordinaryPower, NilpotencySpectrumRefutation.ordinaryPower]
    · rw [NilpotencySpectrum.ordinaryPower, NilpotencySpectrumRefutation.ordinaryPower]
      apply iSup_congr
      intro i
      have hi := i.isLt
      rw [ih (i.val + 1) (by omega), ih (n + 1 - i.val) (by omega)]
      rfl

private theorem indexExists_iff (K : Type) [Field K] (n k : ℕ) :
    NilpotencySpectrum.indexExists K n k ↔ NilpotencySpectrumRefutation.indexExists K n k := by
  unfold NilpotencySpectrum.indexExists NilpotencySpectrumRefutation.indexExists
  simp only [ordinaryPower_eq]
  rfl

private theorem target_iff_upstream :
    wishpool_target_prop ↔ NilpotencySpectrumRefutation.claim := by
  unfold wishpool_target_prop NilpotencySpectrumRefutation.claim
  simp only [indexExists_iff]
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => NilpotencySpectrumRefutation.result (target_iff_upstream.mp h)
