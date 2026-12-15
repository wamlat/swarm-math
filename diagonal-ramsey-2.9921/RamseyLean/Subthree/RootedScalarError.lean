import Subthree.RootedGain

/-! The mean square error of a scalar prediction is the difference of the two second moments. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

variable (h : HasMoments μ x) (P : Level W) (z : Seq (Cols I))

def variance (u : Rows I) := (P.law μ).mean fun a => ⟪u,P.value h a⟫^2

lemma variance_test (u : Rows I) :
    ⟪join (squareMap I) u u,prediction (squareMap I) h h P⟫ = variance h P u := by
  rw [real_inner_comm,prediction,joint_test,variance]
  simp only [real_inner_comm u,pow_two]

lemma variance_lim :
    Tendsto (fun i => (μ i).mean fun w =>
      P.pred h z i w * ⟪z.val i,x i w⟫) U (𝓝 (variance h P (image z))) := by
  have ht := P.vector_lim h (fun a => ⟪image z,P.value h a⟫ • z)
  have hv (a : ℝ) (i : ℕ) : (a • z).val i = a • z.val i := rfl
  simp only [Ultra.image_smul,hv,real_inner_smul_left] at ht
  simpa only [variance,Level.pred,pow_two] using! ht

lemma error_lim :
    Tendsto (fun i => (μ i).mean fun w => P.err h z i w ^ 2) U
      (𝓝 (second μ x z - variance h P (image z))) := by
  have hh := ((h.second_limit z).sub ((variance_lim h P z).const_mul 2)).add
    (P.law_lim μ fun a => ⟪image z,P.value h a⟫^2)
  have he (i) (w : W i) : P.err h z i w ^ 2 = ⟪z.val i,x i w⟫^2 -
      2 * (P.pred h z i w * ⟪z.val i,x i w⟫) + P.pred h z i w ^ 2 := by
    unfold Level.err
    ring
  rw [show second μ x z - variance h P (image z) =
    second μ x z - 2 * variance h P (image z) + variance h P (image z) by ring]
  simp only [he,Weights.mean_add,Weights.mean_sub,Weights.mean_scale]
  exact hh

lemma variance_le : variance h P (image z) ≤ second μ x z :=
  sub_nonneg.mp (ge_of_tendsto' (error_lim h P z) fun i =>
    (μ i).mean_nonneg fun _ => sq_nonneg _)

end Subthree.Frob.Tensor.Rooted
