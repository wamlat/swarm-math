import Subthree.NuclearProjection

/-! Nuclear norm of the actual conditional prediction on a common
partition. The estimate also allows two different small partitions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe

variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

variable [DecidableEq W] [DecidableEq L]

lemma estimate_length (hf : Family μ f n k C) (z : W → W) {b : ℝ} (hb : size z ≤ b) :
    ‖rows μ (estimates μ z f)‖^2 ≤ lengthBound n k C (Rates.penalty n) b := by
  rw [row_length]
  apply (length_cost hf z).trans
  have hp := hf.width
  have hc := hf.constant
  apply div_le_div_of_nonneg_right _ (speed_pos (by positivity : 0 < k*C)).le
  exact add_le_add_right (hb.trans (le_add_of_nonneg_right
    (div_nonneg (Rates.label_pos _ _) (Rates.penalty_pos n).le))) _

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
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (V i)]

theorem prediction_nuclear (R : Lists W L n) (S : Lists V L n)
    (P : Partition W n) (Q : Partition V n) :
    ∃ b : ℕ → ℝ, Rates.Slow b ∧ ∀ᶠ i in U, nuclear ((R.conditional S P Q).val i) ≤ b (n i) := by
  obtain ⟨a,ha,hu⟩ := P.size_bound
  obtain ⟨b,hb,hv⟩ := Q.size_bound
  refine ⟨_,(Rates.length_limit R.k R.C ha).add (Rates.length_limit S.k S.C hb),?_⟩
  filter_upwards [R.valid,S.valid,hu,hv] with i hi hj hp hq
  let T := (R.conditioned P).matrix i
  let X := (S.conditioned Q).matrix i
  apply (factor_nuclear T X).trans
  apply le_trans _ (add_le_add (estimate_length hi _ hp) (estimate_length hj _ hq))
  change ‖T‖*‖X‖ ≤ ‖T‖^2 + ‖X‖^2
  nlinarith only [sq_nonneg (‖T‖-‖X‖),sq_nonneg (‖T‖+‖X‖)]

end Lists
end Subthree.Frob
