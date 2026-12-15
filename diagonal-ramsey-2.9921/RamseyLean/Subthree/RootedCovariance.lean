import Subthree.RootedScalarError

/-! The unconditioned second moment bounds the energy of all finite observations. -/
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

variable (h : HasMoments μ x) (P : Level W)

def covariance : Seq (Cols (fun i => I i × I i)) :=
  Ultra.Seq.mk (H := Cols (fun i => I i × I i))
    (fun i => meanVec (μ i) fun w => box (squareMap I i) (x i w) (x i w)) (by
      apply bounded_square (h 1)
      filter_upwards with i
      rw [mean_square]
      simp only [Weights.avg,kernel,box_inner,gramMoment,pow_two,Nat.mul_one,le_refl])

lemma covariance_test (z : Seq (Cols I)) :
    ⟪join (squareMap I) (image z) (image z),image (covariance h)⟫ = second μ x z := by
  rw [join_image]
  apply tendsto_nhds_unique (image_inner _ _)
  apply (h.second_limit z).congr'
  filter_upwards with i
  change evaluation _ _ _ _ = ⟪box (squareMap I i) (z.val i) (z.val i),
    meanVec (μ i) (fun w => box (squareMap I i) (x i w) (x i w))⟫
  simp only [evaluation,mean_test,box_inner,pow_two]

lemma projection_inequality (u : Rows I) :
    ⟪join (squareMap I) u u,prediction (squareMap I) h h P⟫ ≤
      ⟪join (squareMap I) u u,image (covariance h)⟫ := by
  obtain ⟨z,rfl⟩ := representative u
  rw [variance_test,covariance_test]
  exact variance_le h P z

theorem energy_bound : energy h P ≤ ‖image (covariance h)‖^2 := by
  let v := prediction (squareMap I) h h P
  have hh : ‖v‖^2 ≤ ⟪v,image (covariance h)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hf (u : Rows (fun i => I i × I i)) :
        ⟪v,u⟫ = (P.law μ).mean fun a =>
          ⟪join (squareMap I) (P.value h a) (P.value h a),u⟫ := by
      simp only [v,prediction,joint,sum_inner,real_inner_smul_left,Weights.mean]
    rw [hf,hf]
    exact (P.law μ).mean_mono fun _ => projection_inequality h P _
  have hn := norm_sub_sq_real v (image (covariance h))
  change ‖v‖^2 ≤ _
  linarith only [hh,hn,sq_nonneg ‖v-image (covariance h)‖]

end Subthree.Frob.Tensor.Rooted
