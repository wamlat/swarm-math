import Subthree.CellLevel

/-! A finite probability law on the labels and the change of variables formula for each refinement. -/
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

lemma scalar_lim (μ : ∀ i, Weights (W i)) (P : Level W) (g : P.Label → ℝ) :
    Tendsto (fun i => (μ i).mean fun w => g (P.tag i w)) U
      (𝓝 (∑ a, prob μ (P.event a) * g a)) := by
  apply P.by_label μ (fun _ _ => g)
  intro a
  simp only [Weights.mean_right]
  exact (prob_lim μ (P.event a)).mul_const _

def law (P : Level W) (μ : ∀ i, Weights (W i)) : Weights P.Label where
  mass a := prob μ (P.event a)
  nonneg a := prob_nn μ _
  total := by
    have he := P.scalar_lim μ (fun _ => 1)
    simp only [Weights.mean_const,mul_one] at he
    exact tendsto_nhds_unique he tendsto_const_nhds

lemma law_lim (μ : ∀ i, Weights (W i)) (P : Level W) (g : P.Label → ℝ) :
    Tendsto (fun i => (μ i).mean fun w => g (P.tag i w)) U (𝓝 ((P.law μ).mean g)) :=
  P.scalar_lim μ g

lemma weighted_lim (μ : ∀ i, Weights (W i)) (P : Level W) (f : Mask W) (g : P.Label → ℝ) :
    Tendsto (fun i => (μ i).mean fun w => f.f i w * g (P.tag i w)) U
      (𝓝 (∑ a, mean μ (restrict (P.event a) f) * g a)) := by
  apply P.by_label μ (fun i w a => f.f i w * g a)
  intro a
  simp only [← mul_assoc,Weights.mean_right]
  exact (mean_lim μ (restrict (P.event a) f)).mul_const _

variable {t : Q.Label → P.Label}

lemma lift_mean (μ : ∀ i, Weights (W i)) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (g : P.Label → ℝ) : (Q.law μ).mean (fun b => g (t b)) = (P.law μ).mean g := by
  have he := Q.law_lim μ (fun b => g (t b))
  simp_rw [ht] at he
  exact tendsto_nhds_unique he (P.law_lim μ g)


end Level

end Cells

end Subthree.Frob
