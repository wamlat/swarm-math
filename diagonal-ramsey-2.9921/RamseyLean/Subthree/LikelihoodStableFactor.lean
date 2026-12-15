import Subthree.LikelihoodProductPerturbation

/-! A polynomial multiplier can use the original or the clamped matrix in the coupled estimate. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

lemma Poly.eval_measurable (hf : Poly f) (X : Sample) : Measurable (X.eval f) :=
  (hf.standard_continuous _ _).measurable

lemma Stable.factor (h : ClampLimit l L) (hf : Stable l f) (hg : Poly g)
    (he : 0 < ε) : ∀ᶠ X in l,
      Upper X.law (fun w => X.change f w * |X.eval g w|) ε ∧
      Upper X.law (fun w => X.change f w * |X.capped.eval g w|) ε := by
  obtain ⟨A,hA,_,ha⟩ := hf.1.square_budget h.nonneg
  obtain ⟨D,hD,_,hd⟩ := (hg.pow 2).square_budget h.nonneg
  let δ := ε/2/(A+A+D+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hη := mul_pos hδ (half_pos he)
  have ht : δ*(A+A+D) + δ⁻¹ * (δ*(ε/2)) ≤ ε := by
    have hh : δ*(A+A+D+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    rw [inv_mul_cancel_left₀ hδ.ne']
    linarith
  filter_upwards [h.size,hf.2 _ hη] with X hx hu
  have hz : ‖X.capped.matrix‖ ≤ L := X.capped_size.trans hx.2
  have h₁ := ha X.v X.matrix hx.1 hx.2 X.symm
  have h₂ := ha X.capped.v X.capped.matrix hx.1 hz X.capped.symm
  exact ⟨(perturb_factor (hf.1.eval_measurable X) (hf.1.eval_measurable X.capped)
    (hg.eval_measurable X) h₁ h₂ (hd X.v X.matrix hx.1 hx.2 X.symm) hδ hu).weaken ht,
    (perturb_factor (hf.1.eval_measurable X) (hf.1.eval_measurable X.capped)
    (hg.eval_measurable X.capped) h₁ h₂
    (hd X.capped.v X.capped.matrix hx.1 hz X.capped.symm) hδ hu).weaken ht⟩

end Chaos

end Subthree.Frob.Residual.Retain
