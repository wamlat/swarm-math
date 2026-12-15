import Subthree.InverseSupport

/-! One deletion meets the operator cap and acts by a projection on either side. The removed part has a controlled rank and factorization. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

structure Deletion (S : Finset A) (z y : Vec (A → I)) (a : ℝ) : Prop where
  left : Acts S z y
  right : Acts Sᶜ z y
  cap : Op (cut S y) a
  removed : ∃ P : Matrix (Key S I) (Key S I) ℝ, IsProj P ∧ a^2*‖P‖^2 ≤ ‖z‖^2 ∧
    cut S (z-y) = P*cut S z
  factor : ∃ R : Matrix (Key Sᶜ I) (Key S I) ℝ, Op R a⁻¹ ∧
    cut S (z-y) = cut S z * R * cut S z

theorem delete_exists (S : Finset A) (z : Vec (A → I)) (ha : 0 < a) :
    ∃ y, Deletion S z y a := by
  classical
  let X := cut S z
  obtain ⟨e⟩ := spectrum X zero_le_one
  let P := e.E (a^2)
  let Q := (dual e).E (a^2)
  have hp : IsProj P := e.isProj _
  have hq : IsProj Q := (dual e).isProj _
  have he : P*X = X*Q := by
    rw [show P = X*inverse e a from (inverse_right e ha).symm,Matrix.mul_assoc,
      inverse_left e ha]
  let y := fold (whole S I) ((1-P)*X)
  have hy : cut S y = (1-P)*X := flat_fold _ _
  have ht : cut S (z-y) = P*X := by
    change X - cut S y = _
    rw [hy,Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel]
  refine ⟨y,⟨_,hp.compl.bound,hy⟩,opposite_iff.mpr ⟨_,hq.compl.bound,?_⟩,?_,
    ⟨P,hp,?_,ht⟩,⟨_,inverse_op e ha,?_⟩⟩
  · rw [hy,Matrix.sub_mul,Matrix.one_mul,he,Matrix.mul_sub,Matrix.mul_one]
  · have ho : Op ((1-P)*X) (√(a^2/1)) := e.E_compl zero_lt_one (sq_pos_of_pos ha)
    rw [hy]
    rwa [div_one,Real.sqrt_sq ha.le] at ho
  · rw [Localize.projection_norm hp,← cut_size S]
    exact Localize.high_size e _
  rw [ht]
  change P*X = X*inverse e a*X
  rw [inverse_right e ha]

end Trim

end Residual

end Subthree.Frob
