import Subthree.ClippedMoment

/-! An auxiliary bounded kernel at a stipulated error, after multiplication by a constant scale. -/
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

variable {ρ : Weights I} {Y : I → W → ℝ} {Z : I → V → ℝ} {t D H : ℝ}

def Approx (ρ : Weights I) (ν : Weights V) (Z : I → V → ℝ) (t u C : ℝ) :=
  ∃ Z' : I → V → ℝ, (∀ i y, |Z' i y| ≤ u) ∧ t^3 * ‖encode ρ ν Z - encode ρ ν Z'‖ ≤ C

lemma truncate_scaled (ht : 1 ≤ t) (hu : 0 ≤ u) (hb : u ≤ t^2)
    (h : ρ.mean (fun i => ν.mean fun y => |Z i y|^12) ≤ C) :
    Approx ρ ν (fun i y => u*Z i y) t (u*t) (√C) := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  refine ⟨fun i y => u*clip t (Z i y),?_,?_⟩
  · intro i y
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (clip_le hp.le _) hu
  rw [encode_smul,encode_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,← mul_assoc]
  apply le_trans _ (clip_error hp.le h)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show 5 = 3+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma truncate_start (ht : 1 ≤ t) (h : ρ.mean (fun i => ν.mean fun y => |Z i y|^12) ≤ C) :
    Approx ρ ν Z t t (√C) := by
  simpa only [one_mul] using truncate_scaled ht zero_le_one (one_le_pow₀ ht) h


end Residual

end Subthree.Frob
