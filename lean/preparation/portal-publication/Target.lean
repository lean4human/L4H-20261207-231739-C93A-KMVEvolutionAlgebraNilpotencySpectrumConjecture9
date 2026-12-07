import Mathlib

/-- A bilinear multiplication with a natural basis. -/
def NilpotencySpectrum.IsEvolutionAlgebra {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι K V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- The linear span of pairwise products from two subspaces. -/
def NilpotencySpectrum.productSpace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (U W : Submodule K V) : Submodule K V :=
  Submodule.span K {z | ∃ x ∈ U, ∃ y ∈ W, μ x y = z}

/-- The positive lower powers, with all ordered positive splits of the degree.
The unused degree zero is set to the zero subspace. -/
def NilpotencySpectrum.ordinaryPower {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : ℕ → Submodule K V
  | 0 => ⊥
  | 1 => ⊤
  | n + 2 => ⨆ i : Fin (n + 1), NilpotencySpectrum.productSpace μ
      (NilpotencySpectrum.ordinaryPower μ (i.val + 1)) (NilpotencySpectrum.ordinaryPower μ (n + 1 - i.val))
termination_by n => n

/-- An evolution algebra of dimension n and ordinary nilpotency index k + 1. -/
def NilpotencySpectrum.indexExists (K : Type) [Field K] (n k : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
    (μ : V →ₗ[K] V →ₗ[K] V),
    Module.finrank K V = n ∧ NilpotencySpectrum.IsEvolutionAlgebra μ ∧
      NilpotencySpectrum.ordinaryPower μ (k + 1) = ⊥ ∧ NilpotencySpectrum.ordinaryPower μ k ≠ ⊥

/-- The two binary alternatives, with n - 1 computed in the integers. -/
def NilpotencySpectrum.predicted (n k : ℤ) : Prop :=
  (∃ a : ℕ, k = 2 ^ a ∧ (a : ℤ) ≤ n - 1) ∨
  (2 ≤ ((Nat.digits 2 k.toNat).count 1) ∧
    (Nat.log 2 k.toNat : ℤ) + ((Nat.digits 2 k.toNat).count 1 : ℤ) ≤ n - 1)

/-- arXiv:2610.22248v1, §2.3, Conjecture 9 (Spectrum of nilpotency indices). -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n k : ℤ), 0 ≤ n → 1 ≤ k →
    (NilpotencySpectrum.indexExists K n.toNat k.toNat ↔ NilpotencySpectrum.predicted n k)
