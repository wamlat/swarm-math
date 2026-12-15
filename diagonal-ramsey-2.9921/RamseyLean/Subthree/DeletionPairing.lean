import Subthree.FourthByTest

/-! Transfer singleton projections to the test moment. Use the removed norm directly for internal cuts. -/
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

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

omit [Nonempty I] in
lemma abs_pair (x m : Vec (A → I)) : |⟪x,m⟫| ≤ ‖x‖*‖m‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

lemma Deletion.transfer (h : Deletion S z y a) (ha : 0 < a) (hs : ‖z‖ ≤ a*r)
    (hm : Small S m r ε) : |⟪z-y,m⟫| ≤ ‖z‖*ε := by
  obtain ⟨P,hp,hh,he⟩ := h.rank ha hs
  rw [← cut_pair S,he,move_left,hp.symm,← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  rw [cut_size]
  exact mul_le_mul_of_nonneg_left (hm P hp.bound hh) (norm_nonneg _)

omit [Nonempty I] in
lemma split_pair (x z y m : Vec (A → I)) :
    |⟪x-y,m⟫| ≤ |⟪x-z,m⟫| + |⟪z-y,m⟫| := by
  have hh : ⟪x-y,m⟫ = ⟪x-z,m⟫ + ⟪z-y,m⟫ := by
    rw [← inner_add_left,sub_add_sub_cancel]
  rw [hh]
  exact abs_add_le _ _

end Trim

end Residual

end Subthree.Frob
