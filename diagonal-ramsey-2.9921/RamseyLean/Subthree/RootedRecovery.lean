import Subthree.RootedAccurate

/-! The limiting outer product has the original mixed moment on every product test. -/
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

variable (e : ∀ i, I i × J i ≃ K i) (h : HasMoments μ x) (g : HasMoments μ y)
  (z : Seq (Cols I)) (t : Seq (Cols J)) (P : Level W)

lemma partial_test :
    Tendsto (fun i => (μ i).mean fun w =>
      P.pred h z i w * ⟪t.val i,y i w⟫) U
      (𝓝 ⟪join e (image z) (image t),prediction e h g P⟫) := by
  have hv (a : ℝ) (i : ℕ) : (a • t).val i = a • t.val i := rfl
  have hr := P.vector_lim g (fun a => ⟪image z,P.value h a⟫ • t)
  rw [real_inner_comm,prediction,joint_test]
  simp only [hv,Ultra.image_smul,real_inner_smul_left] at hr
  simpa only [Level.pred,real_inner_comm (image t),real_inner_comm (image z)] using! hr

lemma partial_bound {b : ℝ} (hb : Tendsto (fun i => (μ i).mean fun w =>
    ⟪z.val i,x i w⟫ * ⟪t.val i,y i w⟫) U (𝓝 b)) :
    (b - ⟪join e (image z) (image t),prediction e h g P⟫)^2 ≤
      (second μ x z - variance h P (image z)) * second μ y t := by
  apply le_of_tendsto_of_tendsto' ((hb.sub (partial_test e h g z t P)).pow 2)
    ((error_lim h P z).mul (g.second_limit t))
  intro i
  rw [← Weights.mean_sub]
  simp only [← sub_mul]
  exact Variation.cs (μ i) (P.err h z i) (fun w => ⟪t.val i,y i w⟫)

theorem recovered {b : ℝ} (hb : Tendsto (fun i => (μ i).mean fun w =>
    ⟪z.val i,x i w⟫ * ⟪t.val i,y i w⟫) U (𝓝 b)) :
    Tendsto (fun P => ⟪join e (image z) (image t),prediction e h g P⟫) atTop (𝓝 b) := by
  have hv := (accurate h z).mul_const (second μ y t)
  rw [zero_mul] at hv
  have ht := squeeze_sq hv (Eventually.of_forall fun P => partial_bound e h g z t P hb)
  simpa only [sub_sub_cancel,sub_zero] using! ht.const_sub b

end Subthree.Frob.Tensor.Rooted
