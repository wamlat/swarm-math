import Subthree.LowerCut

/-! A retained support projection has small trace and a bounded fourth moment. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

lemma LowerCut.trace (hc : LowerCut X P Y δ b) :
    δ*P.trace ≤ X.trace := by
  simpa only [Matrix.trace_smul,smul_eq_mul] using trace_le hc.large

lemma cost_proj (hp : IsProj P) (μ : Weights W) (x : W → Vec I) :
    cost μ x P = μ.mean (fun i => ‖P*x i‖^4) := by
  apply congrArg μ.mean
  funext i
  rw [show 4 = 2*2 by rfl,pow_mul,← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,
    hp.gram]

lemma LowerCut.fourth (hc : LowerCut X P Y δ b) (hd : 0 < δ) (μ : Weights W)
    (x : W → Vec I) : δ^2 * μ.mean (fun i => ‖P*x i‖^4) ≤ cost μ x X := by
  have hh := cost_mono μ x (hc.proj.pos.smul hd.le) hc.large
  rw [← cost_proj hc.proj]
  simpa only [cost,Matrix.smul_mul,real_inner_smul_right,mul_pow,Weights.mean_scale] using hh

lemma positive_support {F : Matrix I I ℝ} (hp : IsProj F) (hx : X.PosSemidef)
    (h : (Y-X).PosSemidef) (hy : F*Y = Y) : F*X = X := by
  classical
  obtain ⟨s⟩ := positive_root hx
  have he := positive_energy h (1-F)
  have heq : Y*F = Y := by
    simpa only [Matrix.transpose_mul,hp.symm,positive_symm (by
      simpa only [sub_add_cancel] using h.add hx : Y.PosSemidef)] using congrArg transpose hy
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,heq,sub_self,zero_sub,inner_neg_right,
    ← s.gram,Matrix.mul_assoc,← move_left,real_inner_self_eq_norm_sq] at he
  have hz : s.S*(1-F) = 0 := norm_eq_zero.mp (by nlinarith only [he])
  have hq : X*F = X := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz
    rw [← s.gram,Matrix.mul_assoc,← hz]
  simpa only [Matrix.transpose_mul,hp.symm,positive_symm hx] using congrArg transpose hq


end Localize

end Residual

end Subthree.Frob
