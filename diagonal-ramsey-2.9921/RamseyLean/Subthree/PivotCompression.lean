import Subthree.RunNormalized

/-! A contraction on row vectors preserves both hypotheses on the linear columns. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

variable {D : ∀ i, Matrix (J i) (I i) ℝ}

lemma Fourth.compress (hx : Fourth μ n x) (hd : ∀ᶠ i in U, Op (D i) 1) :
    Fourth μ n (fun i w => D i * x i w) := by
  unfold Fourth at *
  apply squeeze_zero' (.of_forall fun _ => mul_nonneg (sq_nonneg _) (Slots.gram_nonneg _ _ _)) _ hx
  filter_upwards [hd] with i hi
  exact mul_le_mul_of_nonneg_left (compressed_moments hi (μ i) (x i) 4) (sq_nonneg _)

lemma AllMoments.compress (hx : AllMoments μ x) (hd : ∀ᶠ i in U, Op (D i) 1) :
    AllMoments μ (fun i w => D i * x i w) := by
  intro p
  apply MomentBound.of_majorant (hx p)
  filter_upwards [hd] with i hi
  apply Weights.mean_mono
  intro w
  have h := hi (x i w)
  rw [one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h p

variable {f T : ∀ i, W i → V i → ℝ} {A : ∀ i, Matrix (W i) (W i) ℝ}

theorem expansion_of_mixed (hf : Powers μ ν f) (hT : Powers μ ν T)
    (hm : Fourth ν n (fun i => column (μ i) (T i)))
    (ha : ∀ᶠ i in U, Op (A i) 1)
    (he : Invisible n fun i => encode (μ i) (ν i) (fun w v => f i w v - 1) -
      A i * encode (μ i) (ν i) (T i)) :
    Expansion ν n (fun i => column (μ i) (f i)) (fun i => base (μ i))
      (fun i v => A i * column (μ i) (T i) v) := by
  refine ⟨fun _ => base_unit _,hf.columns,hT.columns.compress ha,hm.compress ha,?_⟩
  unfold Columns
  simp_rw [analysis_sub _ (fun v => column _ _ v - base _) _,← column_center,
    analysis_map,column_analysis,← Matrix.transpose_mul,← Matrix.transpose_sub]
  exact he.transpose

end Pivot

end Residual

end Subthree.Frob
