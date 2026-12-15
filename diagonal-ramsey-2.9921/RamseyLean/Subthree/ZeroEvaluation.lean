import Subthree.WeightedTensors

/-! Vanishing of the second moment is equivalent to orthogonality
to every weighted moment of the row vector. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

lemma sq_zero {x : ℝ} (hx : x^2 ≤ 0) : x = 0 := by nlinarith

theorem HasMoments.zero_iff (z : Seq (Cols I)) :
    second μ T z = 0 ↔ ∀ f : Mask W, ⟪image z,image (h.weighted f)⟫ = 0 := by
  constructor
  · intro he f
    obtain ⟨M,hM⟩ := f.bound
    have hu : ⟪image z,image (h.weighted f)⟫^2 ≤ M^2 * second μ T z := by
      apply le_of_tendsto_of_tendsto ((h.test z f).pow 2) ((h.second_limit z).const_mul (M^2))
      filter_upwards [hM] with i hi
      have hl : (μ i).mean (fun w => f.f i w ^ 2) ≤ M^2 :=
        (μ i).mean_le fun w => sq_le_sq.mpr ((hi w).trans (le_abs_self _))
      exact (Variation.cs (μ i) (f.f i) (fun w => ⟪z.val i,T i w⟫)).trans
        (mul_le_mul_of_nonneg_right hl ((μ i).mean_nonneg fun _ => sq_nonneg _))
    rw [he,mul_zero] at hu
    exact sq_zero hu
  intro hz
  let f := Mask.signs (fun i w => ⟪z.val i,T i w⟫)
  have ht := le_of_tendsto_of_tendsto' ((h.second_limit z).pow 2)
    ((h.test z f).mul ((h.evaluation z 2).converges.const_add 1))
    (fun i => sign_control (μ i) (fun w => ⟪z.val i,T i w⟫))
  rw [hz f,zero_mul] at ht
  exact sq_zero ht

def Diffuse (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i)) :=
  ∀ z : Seq (Cols I), second μ T z = 0

def mass (A : Type) [Fintype A] [DecidableEq A] (h : HasMoments μ T)
    (f : Mask W) : Seq (Slots A I) :=
  (h.rows A).weighted f

end Tensor
end Subthree.Frob
