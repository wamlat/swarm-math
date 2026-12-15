import Subthree.SynthesisBound

/-! A linear combination of a matrix family agrees with the action of its table in product coordinates. -/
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

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

def linear (A : K → Matrix J I ℝ) (v : Vec K) := ∑ k, v k () • A k

omit [Fintype I] [Fintype J] in
lemma linear_eq (A : K → Matrix J I ℝ) (v : Vec K) :
    linear A v = Quad.flatten (table A * v) := by
  ext i j
  simp only [linear,Quad.flatten,flat,Matrix.of_apply,Equiv.refl_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,table,mul_comm (v _ ())]

lemma linear_norm (A : K → Matrix J I ℝ) (v : Vec K) :
    ‖linear A v‖ = ‖table A*v‖ := by
  rw [linear_eq]
  exact flat_norm _ _

lemma table_iff {b : ℝ} (hb : 0 ≤ b) :
    Op (table A) b ↔ ∀ v : Vec K, ‖linear A v‖^2 ≤ b^2 * ∑ k, (v k ())^2 := by
  simp only [linear_norm,← squares,← mul_pow]
  constructor
  · exact fun h v => pow_le_pow_left₀ (norm_nonneg _) (h _) _
  intro hh
  apply op_of_cols hb
  exact fun v => le_of_sq_le_sq (hh v) (by positivity)

end Localize

end Residual

end Subthree.Frob
