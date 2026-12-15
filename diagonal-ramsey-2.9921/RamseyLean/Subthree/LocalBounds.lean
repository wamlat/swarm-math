import Subthree.ThirdLoss

/-! Uniform size, covariance, and fourth moment estimates for the two inputs and all their contractions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

structure Bounds (μ : Weights W) (x : W → Vec I) (n D : ℝ) : Prop where
  power : 0 < n
  unit : 1 ≤ D
  variance : Variance μ x (D/n)
  energy : μ.mean (fun i => ‖x i‖^2) ≤ D*n
  fourth : gramMoment μ x 4 ≤ D^2

namespace Bounds
variable (h : Bounds μ x n D)
include h

lemma pos : 0 < D := zero_lt_one.trans_le h.unit

lemma image {A : Matrix J I ℝ} (ha : Op A 1) : Bounds μ (projectRows A x) n D := by
  refine ⟨h.power,h.unit,h.variance.compose (div_pos h.pos h.power).le ha,?_,
    (compressed_moments ha μ x 4).trans h.fourth⟩
  apply le_trans _ h.energy
  apply μ.mean_mono
  intro i
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [projectRows,one_mul] using ha (x i)) _

lemma second : gramMoment μ x 2 ≤ D^2 := by
  have hn := h.power
  exact ((gram_variance h.variance).trans
    (mul_le_mul_of_nonneg_left h.energy (div_pos h.pos hn).le)).trans_eq (by field_simp)

lemma discard (hp : IsProj P) (ht : P.trace ≤ ε^2*n^2) :
    gramMoment μ (projectRows P x) 2 ≤ (D*ε)^2 := by
  rw [mul_pow]
  exact small_loss h.power h.variance h.pos.le hp ht

lemma mixed_bound (hy : Bounds μ y n D) : mixedThird μ x y ≤ D^2 := by
  have he := triple_bound hy.second h.fourth h.fourth h.pos.le h.pos.le
  unfold triple at he
  simpa only [mixedThird,sq,mul_comm (kernel y _ _)] using he

end Bounds

end Localize

end Residual

end Subthree.Frob
