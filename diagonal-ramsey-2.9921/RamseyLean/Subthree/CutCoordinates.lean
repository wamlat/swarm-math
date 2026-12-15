import Subthree.UpperCutEnergy

/-! Give the retained subspace explicit coordinates and all four estimates needed for the two cutoffs. -/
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

def Coordinates (P : Matrix I I ℝ) :=
  ∃ (K : Type) (_ : Fintype K) (F : Matrix K I ℝ),
    Op F 1 ∧ Fᵀ*F = P ∧ (Fintype.card K:ℝ) = P.trace

lemma coordinate_norm (hp : IsProj P) {F : Matrix K I ℝ} (hf : Fᵀ*F = P) (z : Vec I) :
    ‖F*z‖^2 = ‖P*z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,move_left,move_left P,
    ← Matrix.mul_assoc,hf,← Matrix.mul_assoc,hp.symm,hp.square]

lemma coordinate_cost (hp : IsProj P) {F : Matrix K I ℝ} (hf : Fᵀ*F = P)
    (μ : Weights W) (x : W → Vec I) :
    energy μ (fun i => F*x i) = energy μ (fun i => P*x i) := by
  simp only [energy,coordinate_norm hp hf]

variable [DecidableEq I]

structure Cut (μ : Weights W) (x : W → Vec I) (b : ℝ) (P : Matrix I I ℝ) : Prop where
  proj : IsProj P
  coords : Coordinates P
  low : Variance μ (fun i => (1-P)*x i) b
  count : b*P.trace ≤ energy μ x
  high : b*energy μ (fun i => P*x i) ≤ gramMoment μ x 2
  size : b^2*P.trace ≤ gramMoment μ x 2

theorem cut_exists (μ : Weights W) (x : W → Vec I) (hb : 0 < b) :
    ∃ P, Cut μ x b P := by
  classical
  obtain ⟨s⟩ := spectrum (analysis μ x)ᵀ zero_le_one
  refine ⟨s.E b,s.isProj b,?_,low_variance s hb,?_,upper_moment s b,upper_card s hb.le⟩
  · exact ⟨keep s.d b,_,restrictAxes s.p s.d b,restrictAxes_op _ _ _,
      restrictAxes_gram _ _ _,thin_card _ _ _⟩
  · exact (upper_dimension s b).trans (contracted_energy (s.isProj b).bound μ x)

end Slots

end Subthree.Frob
