import Subthree.CellNormalization

/-! The finite cell loss converges to the sum of limiting normalized errors, including all null labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

variable {h : HasMoments μ x}

def graphLoss (P : Level W) (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (Z : Event W → Seq (Cols I)) (i : ℕ) (f : P.Label → W i → ℝ) :=
  ∑ a, finiteLoss μ x (P.event a) (Z (P.event a)) i (f a)

def actual (h : HasMoments μ x) (f : Mask W) := Ultra.image (h.weighted f)

def model (Z : Event W → Seq (Cols I)) (E : Event W) := Ultra.image (Z E)

lemma finite_lim (h : HasMoments μ x) (E : Event W) (z : Seq (Cols I))
    {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1) :
    Tendsto (fun i => finiteLoss μ x E z i (f.f i))
      U (𝓝 (‖actual h (restrict E f) - mean μ (restrict E f) • Ultra.image z‖^2 / prob μ E)) := by
  rcases (prob_nn μ E).eq_or_lt with hp|hp
  · rw [← hp,div_zero]
    exact rare_loss h hp.symm hf z
  simp_rw [finite_eq μ x E z _ f]
  exact (scaled_distance (h.weighted (restrict E f)) z
    (mean_lim μ (restrict E f))).div (prob_lim μ E) hp.ne'

theorem graph_lim (P : Level W) (h : HasMoments μ x) (Z : Event W → Seq (Cols I))
    {f : P.Label → Mask W} (hf : ∀ a, ∀ᶠ i in U, ∀ w, |(f a).f i w| ≤ 1) :
    Tendsto (fun i => P.graphLoss μ x Z i (fun a => (f a).f i)) U
      (𝓝 (P.loss μ (model Z) (actual h) f)) :=
  tendsto_finsetSum univ fun a _ => finite_lim h _ _ (hf a)


end Level

end Cells

end Subthree.Frob
