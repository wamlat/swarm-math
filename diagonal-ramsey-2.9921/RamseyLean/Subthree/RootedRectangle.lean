import Subthree.RootedArrayLimits

/-! Integrating a kernel on a rectangle of row events using a finite observation. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

def rectangle (μ : ∀ i, Weights (W i)) (T S : Event W) (P : Level W)
    (H : P.Label → P.Label → ℝ) :=
  ∑ a, ∑ b, P.integral μ (Cells.indicator T) a * P.integral μ (Cells.indicator S) b * H a b

lemma visible_mass {f : P.Label → ℝ} (hf : visible T P f) (a : P.Label) :
    P.integral μ (Cells.indicator T) a = (P.law μ).mass a * f a := by
  apply tendsto_nhds_unique (mean_lim μ (Cells.restrict (P.event a) (Cells.indicator T)))
  apply ((prob_lim μ (P.event a)).mul_const (f a)).congr'
  filter_upwards with i
  rw [← Weights.mean_right]
  apply congrArg (μ i).mean
  funext w
  change _ = mark (P.event a) i w * mark T i w
  rw [hf i w]
  by_cases hw : P.tag i w = a
  · rw [hw]
  simp [mark,Level.event,hw]

lemma rectangle_visible {f g : P.Label → ℝ} (hf : visible T P f) (hg : visible S P g)
    (H : P.Label → P.Label → ℝ) :
    rectangle μ T S P H =
      (P.law μ).mean fun a => (P.law μ).mean fun b => f a * g b * H a b := by
  simp only [rectangle,visible_mass T P hf,visible_mass S P hg,Weights.mean,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end Subthree.Frob.Tensor.Rooted
