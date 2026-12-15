import Subthree.DiagonalSupport

/-! Multiplication by the capped inverse times the adjoint is
bounded at each fixed cutoff. This gives a continuous map from the
rectangular Hilbert space to the row space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

namespace Support
variable {A : Generator I J n} (S : Support A)

def cap (A : Generator I J n) (m : ℕ) : Multiplier J J :=
  Coeff.cap (fun i => (spec (A := A) i).q) (fun i => (spec (A := A) i).e) (step_pos m)

def back (m : ℕ) : Multiplier J I where
  T i := √(n i:ℝ) • ((cap A m).T i * (A.T i)ᵀ)
  C := √(1/step m)
  nn := Real.sqrt_nonneg _
  bound := by
    filter_upwards [S.grows.eventually (eventually_gt_atTop (0:ℕ))] with i hi
    have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
    let s := spec (A := A) i
    intro L _ X
    have he := Op.smul (Op.transpose (s.capped_times hp (step_pos m)) (Real.sqrt_nonneg _)) (√(n i:ℝ)) X
    rw [Matrix.transpose_mul,Axes.capped,s.q.symm,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_div (one_div_nonneg.mpr (step_pos _).le),mul_div_cancel₀ _
        (Real.sqrt_pos.mpr hp).ne'] at he
    exact he

lemma middle_eq (B : Generator K J n) (m : ℕ) :
    ((S.back m).right K).lift B.elem = image (B.middle A (cap A m)) := by
  rw [Generator.elem,Maps.lift_image,image_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [S.grows.eventually (eventually_gt_atTop (0:ℕ))] with i hi
  symm
  apply dist_eq_zero.mpr
  change (√(n i:ℝ))⁻¹ • B.T i * (√(n i:ℝ) • ((cap A m).T i * (A.T i)ᵀ)) =
    B.T i * (cap A m).T i * (A.T i)ᵀ
  rw [Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ (by positivity),Matrix.mul_assoc]

lemma u_middle (m : ℕ) : image (S.u m) = image (A.middle A (cap A m)) := by
  rw [image_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [S.grows.eventually (eventually_gt_atTop (0:ℕ))] with i hi
  symm
  apply dist_eq_zero.mpr
  change (spec (A := A) i).normalized (step m) = _
  rw [Spectrum.normalized,Spectrum.H_transfer,inv_smul_smul₀ (by positivity)]
  rfl

lemma u_ops (m : ℕ) : image (S.u m) ∈ ops n I I := by
  refine ⟨1,zero_le_one,S.u m,rfl,Eventually.of_forall fun i => ?_⟩
  intro K _ X
  have h := Op.smul ((spec (A := A) i).H_op (step_pos m)) (n i:ℝ)⁻¹ X
  rw [abs_of_nonneg (by positivity : 0 ≤ (n i:ℝ)⁻¹),mul_one] at h
  rw [one_div]
  exact h

end Support
end Subthree.Frob
