import Subthree.MatrixActions

/-! Realize the list kernels as products of generators and identify
their projected values on the original vertices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe

variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

lemma list_length (hf : Family μ f n k C) : ‖rows μ f‖ ≤ √(k:ℝ)*√(n:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [row_length,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    ← Nat.cast_mul]
  apply μ.mean_le
  intro i
  apply le_trans _ (hf.length i)
  apply sum_le_sum
  intro l _
  rw [sq]
  exact mul_le_of_le_one_right (hf.nonneg i l) (hf.one i l)

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Lists
variable [∀ i, DecidableEq (L i)]

def generator (R : Lists W L n) : Generator W L n where
  T := R.matrix
  C := √(R.k:ℝ) + √(massBound R.k R.C)
  nn := by positivity
  second := R.valid.mono fun _ hi =>
    (list_length hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  fourth := R.valid.mono fun _ hi =>
    (gram_bound hi).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem generator_projection [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (V i)]
    {R : Lists W L n} {S : Lists V L n} {P : Partition W n} {Q : Partition V n}
    (hn : Tendsto n U atTop) (hp : Suitable R P) (hq : Suitable S Q) :
    project n (image (R.generator.pair S.generator)) =
      image (R.counts S) - image (R.conditional S P Q) :=
  projection hn hp hq

end Lists
end Subthree.Frob
