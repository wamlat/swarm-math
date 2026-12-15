import Subthree.GaussianShear

/-! Block coordinates for the action of a shear covariance on a row pair. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def pairVec (x : Vec I) (e : Vec J) : Vec (I ⊕ J) := Matrix.of (Sum.elim x e)

omit [DecidableEq I] [DecidableEq J] in
lemma pair_inner (x u : Vec I) (e v : Vec J) :
    ⟪pairVec x e,pairVec u v⟫ = ⟪x,u⟫ + ⟪e,v⟫ := by
  rw [entries,entries,entries,Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] [DecidableEq J] in
lemma pair_norm (x : Vec I) (e : Vec J) : ‖pairVec x e‖^2 = ‖x‖^2 + ‖e‖^2 := by
  rw [← real_inner_self_eq_norm_sq,pair_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

omit [DecidableEq I] [DecidableEq J] in
lemma tilt_mul (B : Matrix I J ℝ) (x : Vec I) (e : Vec J) :
    tilt B * pairVec x e = pairVec (B*Bᵀ*x + B*e) (Bᵀ*x) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  have hl (u : Vec I) (v : Vec J) (k : I) : pairVec u v (.inl k) j = u k j := rfl
  have hr (u : Vec I) (v : Vec J) (k : J) : pairVec u v (.inr k) j = v k j := rfl
  cases i <;> simp [tilt,hl,hr,Matrix.mul_apply]

omit [DecidableEq I] [DecidableEq J] in
lemma tilt_form (B : Matrix I J ℝ) (x : Vec I) (e : Vec J) :
    ⟪pairVec x e,tilt B * pairVec x e⟫ = 2*⟪x,B*e⟫ + ⟪x,B*Bᵀ*x⟫ := by
  rw [tilt_mul,pair_inner,inner_add_right,← move_left,real_inner_comm x (B*e)]
  ring

end Normal
end Subthree.Ent
