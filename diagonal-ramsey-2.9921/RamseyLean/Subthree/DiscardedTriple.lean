import Subthree.GroupedRanks

/-! The discarded part of one ordinary coordinate has a small contribution even after contracting the grouped coordinate. -/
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

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

open Padded (slot slot_norm slot_bound)
open Localize (padRows pad_read pad_energy pad_envelope)
variable {E H₀ : Type} [Fintype E] [DecidableEq E] [Fintype H₀] [DecidableEq H₀]
  {g : B ⊕ C₀ ≃ A} {z : Vec (A → I)}

open Localize.Fork (joinInput same_size same_op identity_op)
open Quad (kron kron_op)
open Localize (form form_norm form_post form_entry triple gram_variance fourth_product projection_norm)
open Retain (copiesOf)
variable {v : W → Vec K} {X : Matrix K L ℝ} {Q : Matrix J J ℝ} {t : ℝ}

lemma triple_fourth (hx : gramMoment μ x 4 ≤ M) (hy : gramMoment μ y 2 ≤ t)
    (hv : gramMoment μ v 4 ≤ M) :
    ‖form μ 1 x y v‖^4 ≤ t*M := by
  rw [show 4 = 2*2 by rfl,pow_mul,form_norm,one_pow,one_mul]
  have he : triple μ x y v = triple μ y x v := by
    unfold triple
    exact congrArg μ.avg (funext fun i => funext fun j => mul_left_comm _ _ _)
  rw [he]
  apply (Quad.Partition.square_cs μ (kernel y) (fun i j => kernel x i j * kernel v i j)).trans
  apply mul_le_mul hy (fourth_product hx hv) _ ((Slots.gram_nonneg _ _ _).trans hy)
  rw [Weights.avg_rows]
  exact μ.mean_nonneg fun _ => μ.mean_nonneg fun _ => sq_nonneg _

variable [DecidableEq J]

lemma discarded_fourth (hx : gramMoment μ x 4 ≤ M) (hy : energy μ y ≤ d*n)
    (hv : gramMoment μ v 4 ≤ M) (hn : 0 < n) (ht : 0 < t)
    (hq : Slots.Cut μ y (t/n) Q) (ho : Op X 1) :
    ‖form μ 1 x y v * kron (1-Q) X‖^4 ≤ (t*d)*M := by
  rw [form_post,Matrix.transpose_sub,Matrix.transpose_one,hq.proj.symm]
  apply triple_fourth hx
  · apply (gram_variance hq.low).trans
    have hh := (contracted_energy hq.proj.compl.bound μ y).trans hy
    exact (mul_le_mul_of_nonneg_left hh (div_pos ht hn).le).trans_eq (by field_simp)
  exact (compressed_moments (Op.transpose ho zero_le_one) μ v 4).trans hv

end Grouping

end Residual

end Subthree.Frob
