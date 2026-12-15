import Subthree.LoebSquareSpan

/-! Freeze all row products into a single measurable offset and pass each finite signed approximation to the sample limit. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {I : ℕ → Type} [∀ i, Fintype (I i)] {N : ℕ → ℕ}
variable [∀ i, Nonempty (W i)] {Ω : Type} [MeasurableSpace Ω]
  {Y : Point (Pair W) → Ω} {D : SquareRecipe μ I N} {H : D.A → Ω → ℝ}

theorem SquareRecipe.offset (hv : D.visible p) (hr : Reads D.left D.right Y H) :
    ∃ b : Types p → ℝ, Measurable b ∧ Converges (draws μ)
      (fun i w => D.raw i w.1 w.2)
      (fun x => signedSquares H D.c (b (project p x)) (Y x)) := by
  choose u hu ht using fun a => mask_product (D.f a) (D.g a) (hv a).1 (hv a).2
  refine ⟨fun z => -(∑ a, D.c a * u a z),?_,?_⟩
  · exact (Finset.measurable_sum _ fun i _ => measurable_const.mul (hu i)).neg
  have he : ∀ᵐ x ∂pairLaw μ, ∀ a, Tendsto (sampled (single D.left D.right a) x)
    U (𝓝 (H a (Y x))) := ae_all_iff.mpr fun a => (hr.2 a).2
  filter_upwards [he] with x hx
  rw [signedSquares,sub_neg_eq_add,← sum_add_distrib]
  simp_rw [← mul_add]
  exact tendsto_finsetSum univ fun a _ => (((hx a).pow 2).add (ht a x)).const_mul (D.c a)

lemma signed_meas (hr : Reads D.left D.right Y H) {b : Types p → ℝ} (hb : Measurable b) :
    Measurable (fun w : Types p × Ω => signedSquares H D.c (b w.1) w.2) := by
  refine Measurable.sub ?_ (hb.comp measurable_fst)
  exact Finset.measurable_sum _ fun a _ =>
    measurable_const.mul (((hr.2 a).1.comp measurable_snd).pow_const _)

end Subthree.Frob.Loeb
