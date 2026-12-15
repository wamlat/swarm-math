import Subthree.LowerProjection

/-! The upper cutoff removes energy of order N over the scale, with rank of order its square. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

structure Upper (μ : Weights W) (x : W → Vec I) (P : Matrix I I ℝ) (M a : ℝ) : Prop where
  proj : IsProj P
  size : P.trace ≤ a*M^2
  cost : energy μ (fun i => P*deviation μ x i) ≤ a*M

lemma upper_zero (μ : Weights W) (x : W → Vec I) (ha : 0 ≤ a) (hm : 0 ≤ M) :
    Upper μ x 0 M a := by
  refine ⟨⟨Matrix.transpose_zero,Matrix.zero_mul _⟩,?_,?_⟩
  · rw [Matrix.trace_zero]
    positivity
  · simpa [energy,Weights.mean_const] using mul_nonneg ha hm

variable [DecidableEq I]

theorem upper_exists (hn : 0 < N) (hl : 0 < L₀) (hx : Envelope μ x G) :
    ∃ P : Matrix I I ℝ, Upper μ x P (N/L₀) (devEnvelope G 2) ∧
      Coordinates P ∧ Variance μ (trimmed μ P x) (L₀/N) := by
  have ht := div_pos hl hn
  obtain ⟨P,hp⟩ := cut_exists μ (deviation μ x) ht
  refine ⟨P,⟨hp.proj,?_,?_⟩,hp.coords,hp.low⟩
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    exact (hp.size.trans (hx.dev 2)).trans_eq (by field_simp)
  · apply le_of_mul_le_mul_left _ ht
    exact (hp.high.trans (hx.dev 2)).trans_eq (by field_simp)

lemma Upper.support (h : Upper μ x P M a) (hm : 1 ≤ M) (ha : 0 ≤ a) :
    ∃ Q : Matrix I I ℝ, IsProj Q ∧ ‖Q‖ ≤ (a+1)*M ∧
      ∀ i, Q*adjustment μ P x i = adjustment μ P x i := by
  obtain ⟨Q,hq,ht,he⟩ := adjustment_range h.proj μ x
  exact ⟨Q,hq,range_size hq hm (ht.trans (add_le_add h.size le_rfl)) ha,he⟩

end Slots

end Subthree.Frob
