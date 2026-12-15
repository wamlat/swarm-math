import Subthree.RayProjection

/-! The correction lies in the retained subspace augmented by the mean direction. -/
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

lemma enlarge (hp : IsProj P) (z : Vec I) :
    ∃ Q : Matrix I I ℝ, IsProj Q ∧ Q*P = P ∧ Q*z = z ∧ Q.trace ≤ P.trace+1 := by
  let v := z-P*z
  have hv : P*v = 0 := by rw [show v = _ from rfl,Matrix.mul_sub,← Matrix.mul_assoc,hp.square,sub_self]
  have hr := ray_proj v
  have ho := ray_orthogonal hv
  let Q := P + rayProj v
  have hq : Q*P = P := by
    rw [show Q = P + rayProj v from rfl,Matrix.add_mul,hp.square,hp.reverse hr ho,add_zero]
  have he : Q*v = v := by
    rw [show Q = P + rayProj v from rfl,Matrix.add_mul,hv,zero_add,ray_fix]
  refine ⟨Q,hp.combine hr ho,hq,?_,?_⟩
  · have h : P*z+v = z := by unfold v; abel
    calc
      Q*z = Q*(P*z+v) := by rw [h]
      _ = z := by rw [Matrix.mul_add,← Matrix.mul_assoc,hq,he,h]
  · rw [show Q = P + rayProj v from rfl,Matrix.trace_add]
    exact add_le_add le_rfl (ray_rank v)

variable [DecidableEq I]

def trimmed (μ : Weights W) (P : Matrix I I ℝ) (x : W → Vec I) (i : W) :=
  (1-P)*deviation μ x i

def adjustment (μ : Weights W) (P : Matrix I I ℝ) (x : W → Vec I) (i : W) :=
  trimmed μ P x i - x i

lemma adjustment_formula (μ : Weights W) (P : Matrix I I ℝ) (x : W → Vec I) (i : W) :
    adjustment μ P x i = -(meanVec μ x) - P*deviation μ x i := by
  rw [adjustment,trimmed,Matrix.sub_mul,Matrix.one_mul,deviation]
  abel

lemma adjustment_range (hp : IsProj P) (μ : Weights W) (x : W → Vec I) :
    ∃ Q : Matrix I I ℝ, IsProj Q ∧ Q.trace ≤ P.trace+1 ∧
      ∀ i, Q*adjustment μ P x i = adjustment μ P x i := by
  obtain ⟨Q,hq,he,hm,ht⟩ := enlarge hp (meanVec μ x)
  refine ⟨Q,hq,ht,fun i => ?_⟩
  rw [adjustment_formula,Matrix.mul_sub,Matrix.mul_neg,← Matrix.mul_assoc,he,hm]

end Slots

end Subthree.Frob
