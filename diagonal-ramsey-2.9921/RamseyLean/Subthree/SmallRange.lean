import Subthree.CutPairing

/-! Combine the trace and moment constraints with the prescribed subspace. -/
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

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

structure SmallRange (μ : Weights W) (x : W → Vec I) (F P : Matrix I I ℝ)
    (n C : ℝ) : Prop where
  proj : IsProj P
  sub : F*P = P
  tr : P.trace ≤ C*n
  fourth : μ.mean (fun i => ‖P*x i‖^4) ≤ C^2

lemma LowerCut.small (hc : LowerCut X P Y δ b) (hd : 0 < δ)
    (hf : IsProj F) (hs : F*X = X) (ht : X.trace ≤ r*n) (hcost : cost μ x X ≤ r^2) :
    SmallRange μ x F P n (r/δ) := by
  refine ⟨hc.proj,hc.support hd hf hs,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
    exact hc.trace.trans ht
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    rw [← mul_pow,mul_div_cancel₀ _ hd.ne']
    exact (hc.fourth hd μ x).trans hcost

lemma SmallRange.weaken (hs : SmallRange μ x F P n C) (hn : 0 ≤ n)
    (hc : 0 ≤ C) (hle : C ≤ B) : SmallRange μ x F P n B :=
  ⟨hs.proj,hs.sub,hs.tr.trans (mul_le_mul_of_nonneg_right hle hn),
    hs.fourth.trans (pow_le_pow_left₀ hc hle 2)⟩

lemma SmallRange.nested (hs : SmallRange μ x F P n C) (he : X*F = F) :
    SmallRange μ x X P n C :=
  ⟨hs.proj,by rw [← hs.sub,← Matrix.mul_assoc,he],hs.tr,hs.fourth⟩


end Localize

end Residual

end Subthree.Frob
