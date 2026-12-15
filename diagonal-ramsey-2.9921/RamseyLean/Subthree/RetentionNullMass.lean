import Subthree.RetentionNullModels

/-! At every fixed level the labels of limiting mass zero have vanishing total finite mass. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Wick
variable {H : HasMoments μ (joined y z)} {A : Type} [Fintype A] [DecidableEq A]

def rare (μ : ∀ i, Weights (W i)) (P : Level W) (a : P.Label) :=
  Sampling.hit (¬ 0 < prob μ (P.event a))

variable (P : Level W)

lemma law_mass (μ : ∀ i, Weights (W i)) (a : P.Label) (i : ℕ) :
    (finiteSplit μ P i).law.mass a = (μ i).mean (mark (P.event a) i) := by
  change (μ i).mean (fun w => Sampling.hit (P.tag i w = a)) = _
  congr 1


lemma rare_limit (μ : ∀ i, Weights (W i)) :
    Tendsto (fun i => (finiteSplit μ P i).law.mean (rare μ P)) U (𝓝 0) := by
  have hx (a : P.Label) :
      Tendsto (fun i => (finiteSplit μ P i).law.mass a * rare μ P a) U (𝓝 0) := by
    simp only [law_mass]
    rcases (prob_nn μ (P.event a)).eq_or_lt with h|h
    · simpa only [← h,zero_mul] using (prob_lim μ (P.event a)).mul_const (rare μ P a)
    simp only [rare,Sampling.hit_zero (not_not.mpr h),mul_zero]
    exact tendsto_const_nhds
  simpa only [Weights.mean,sum_const_zero] using
    tendsto_finsetSum (a := fun _ => (0:ℝ)) univ (fun a _ => hx a)

end Subthree.Frob.Residual.Retain
