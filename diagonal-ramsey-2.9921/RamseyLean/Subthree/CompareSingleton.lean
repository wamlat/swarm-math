import Subthree.DiscardedTriple

/-! A fixed spectral cutoff gives a quadratic rank budget and a uniform error bound for every grouped test. -/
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

variable [DecidableEq J]

lemma discarded_rank (hy : energy μ y ≤ d*n) (hn : 0 < n) (ht : 0 < t)
    (hq : Slots.Cut μ y (t/n) Q) : ‖Q‖^2 ≤ d/t*n^2 := by
  rw [projection_norm hq.proj]
  apply le_of_mul_le_mul_left _ (div_pos ht hn)
  exact (hq.count.trans hy).trans_eq (by field_simp)

lemma compare_test (hx : gramMoment μ x 4 ≤ M) (hy : energy μ y ≤ d*n)
    (hv : gramMoment μ v 4 ≤ M) (hn : 0 < n) (ht : 0 < t)
    (hq : Slots.Cut μ y (t/n) Q) (ho : Op X 1) (he : 0 < ε) (hc : t*d*M ≤ ε^4) :
    ‖form μ 1 x y v * kron (1 : Matrix J J ℝ) X‖ ≤ ε + ‖form μ 1 x y v * kron Q X‖ := by
  have he₀ : kron (1 : Matrix J J ℝ) X = kron (1-Q) X + kron Q X := by
    exact (congrArg (fun Y => kron Y X) (sub_add_cancel (1 : Matrix J J ℝ) Q).symm).trans
      (Matrix.add_kronecker _ _ _)
  rw [he₀,Matrix.mul_add]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  by_contra! h
  exact (pow_lt_pow_left₀ h he.le (by decide : 4 ≠ 0)).not_ge
    ((discarded_fourth hx hy hv hn ht hq ho).trans hc)

end Grouping

end Residual

end Subthree.Frob
