import Subthree.CoarseGain

/-! The empirical energy converges to the cell energy, including labels of limiting mass zero. -/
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
variable {T : Event W} {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Localize (productRows product_kernel)
variable {E : Event W} {M N : ℝ} {h : HasMoments μ x}

lemma energy_summand (h : HasMoments μ x) (E : Event W) :
    Tendsto (fun i => (μ i).mean (mark E i) * ‖meanVec (condition μ E i) (x i)‖^2)
      U (𝓝 (prob μ E * ‖average h E‖^2)) := by
  rcases (prob_nn μ E).eq_or_lt with hp|hp
  · rw [← hp,zero_mul]
    let f : Mask W := ⟨fun _ _ => 1,1,Eventually.of_forall fun _ _ => by simp⟩
    have hh : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1 := by simp [f]
    simpa only [f,moment,one_smul] using rare_moment h hp.symm hh
  exact (prob_lim μ E).mul ((average_lim h hp).pow 2)

theorem energy_limit (h : HasMoments μ x) (P : Level W) :
    Tendsto (fun i => (finiteSplit μ P i).energy (x i)) U (𝓝 (P.energy h)) := by
  simp only [Split.energy,Weights.mean,law_mass]
  exact tendsto_finsetSum univ fun a _ => energy_summand h (P.event a)

end Subthree.Frob.Residual.Retain
