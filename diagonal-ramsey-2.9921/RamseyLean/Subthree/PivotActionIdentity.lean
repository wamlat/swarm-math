import Subthree.PivotProductMass

/-! The matrix product error equals the mean-square error of adding the pivot actions. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

def difference (f : Fin k → W → V → ℝ) (w : Fin k → W) (y : V) :=
  product f w y - 1 - linearSum (fun a i v => f a i v - 1) w y

omit [Fintype W] [Fintype I] in
lemma action_diff (ν : Weights V) (T : I → V → ℝ) (hz : ∀ i, ν.mean (T i) = 0)
    (f : Fin k → W → V → ℝ) (w : Fin k → W) (i : I) :
    Weighted.comp ν (difference f) (Weighted.flip T) w i =
      Ent.action ν T (product f w) i - ∑ a, Ent.action ν T (f a (w a)) i := by
  unfold Weighted.comp Weighted.flip difference linearSum Ent.action
  simp only [sub_mul,one_mul,sum_mul,Weights.mean_sub,hz,sub_zero]
  rw [← Flat.sum_mean ν (fun y a => f a (w a) y*T i y - T i y)]
  simp only [Weights.mean_sub,hz,sub_zero,mul_comm (T i _)]

lemma action_square (μ : Weights W) (ν : Weights V) (ρ : Weights I)
    (T : I → V → ℝ) (hz : ∀ i, ν.mean (T i) = 0) (f : Fin k → W → V → ℝ) :
    ‖encode (draws k μ) ν (difference f) * (encode ρ ν T)ᵀ‖^2 =
      (draws k μ).mean (fun w => ρ.mean fun i =>
        (Ent.action ν T (product f w) i - ∑ a, Ent.action ν T (f a (w a)) i)^2) := by
  rw [← flip_encode,← encode_comp,encode_norm]
  simp only [Mixed.err,action_diff ν T hz]


end Pivot

end Residual

end Subthree.Frob
