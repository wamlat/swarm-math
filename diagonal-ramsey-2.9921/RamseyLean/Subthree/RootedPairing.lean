import Subthree.RootedJoint

/-! Predicted mixed moments and the contribution of a finer observation. -/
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
  {P Q : Level W} {t : Q.Label → P.Label}

def prediction (P : Level W) := joint e (P.law μ) (P.value h) (P.value g)

def change (t : Q.Label → P.Label) (a : Q.Label) := Q.value h a - P.value h (t a)

lemma lift_product (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (F : P.Label → ℝ) (z : Rows I) :
    (Q.law μ).mean (fun b => ⟪Q.value h b,z⟫ * F (t b)) =
      (P.law μ).mean fun a => ⟪P.value h a,z⟫ * F a := by
  have he := Level.lift_test h ht (fun a => F a • z)
  simpa only [real_inner_smul_left,real_inner_comm z,mul_comm] using he

lemma change_test (ht : ∀ i w, t (Q.tag i w) = P.tag i w) (z : Rows I) (w : Rows J) :
    ⟪prediction e h g Q - prediction e h g P,join e z w⟫ =
      ⟪joint e (Q.law μ) (change h t) (change g t),join e z w⟫ := by
  rw [inner_sub_left,prediction,prediction,joint_test,joint_test,joint_test]
  have hl := lift_product h ht (fun a => ⟪P.value g a,w⟫) z
  have hr := lift_product g ht (fun a => ⟪P.value h a,z⟫) w
  simp only [mul_comm _ ⟪P.value h _,z⟫] at hr
  have hm := Level.lift_mean μ ht (fun a => ⟪P.value h a,z⟫ * ⟪P.value g a,w⟫)
  simp only [change,inner_sub_left,sub_mul,mul_sub,Weights.mean_sub,hl,hr,hm]
  ring

end Subthree.Frob.Tensor.Rooted
