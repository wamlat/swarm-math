import Subthree.SpectrumSlice

/-! Row matrix of a retained interval and its order and trace bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

def sqGram (μ : Weights W) (x : W → Vec I) := encode μ μ (kernel (liftTwo x))

def sliceMat (μ : Weights W) (x : W → Vec I) (n t δ : ℝ) :=
  encode μ μ (kernel (slice μ x n t δ).z)

lemma sqGram_eq : sqGram μ x = D.basis.p.mat D.basis.d := by
  rw [D.basis.row,one_smul,sqGram,← analysis_left,lift_analysis]

lemma slice_upper (hd : 0 ≤ δ) :
    (δ • (1 : Matrix W W ℝ) - sliceMat μ x n t δ).PosSemidef := by
  let E := slice μ x n t δ
  change (δ • (1 : Matrix W W ℝ) - encode μ μ (kernel E.z)).PosSemidef
  rw [E.row_eq,← E.basis.p.one,← E.basis.p.smul,← E.basis.p.sub]
  apply axes_positive
  intro i
  have hh : E.keep (E.basis.d i) = 0 ∨
      E.keep (E.basis.d i) = 1 ∧ t^2 ≤ n*E.basis.d i ∧ E.basis.d i ≤ δ :=
    (keep_slice (μ := μ) (x := x) (n := n) (t := t) (δ := δ) _).1
  rcases hh with h|⟨h,_,hu⟩ <;> simp only [mul_one,sub_nonneg,h,zero_mul,one_mul] <;> assumption

lemma slice_trace :
    t^2 * (sliceMat μ x n t δ).trace ≤ n * (slice μ x n t δ).mass := by
  let E := slice μ x n t δ
  change t^2 * (encode μ μ (kernel E.z)).trace ≤ n * E.mass
  rw [← E.norm_mass,E.row_eq,E.basis.p.trace,E.basis.p.norm_sq,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hh : E.keep (E.basis.d i) = 0 ∨
      E.keep (E.basis.d i) = 1 ∧ t^2 ≤ n*E.basis.d i ∧ E.basis.d i ≤ δ :=
    (keep_slice (μ := μ) (x := x) (n := n) (t := t) (δ := δ) _).1
  rcases hh with h|⟨h,hl,_⟩
  · simp [h]
  rw [h,one_mul,sq (E.basis.d i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (E.basis.dn i)

end Band

end Residual

end Subthree.Frob
