import Subthree.CellUniformLoss

/-! Once a Lipschitz model recovers the moments, the averaged squared error vanishes uniformly in all tests on the original graphs. -/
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

def Accurate (μ : ∀ i, Weights (W i)) (v : ∀ i, W i → Vec (J i))
    (p : ℕ → Level W) (Z : Event W → Seq (Cols J)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ i in U,
    ∀ f : (p l).Label → W i → ℝ, (∀ a w, |f a w| ≤ 1) → (p l).graphLoss μ v Z i f < ε

theorem Exhausts.accurate {h : HasMoments μ x} {p : ℕ → Level W} (hp : Exhausts h p b)
    {v : ∀ i, W i → Vec (J i)} {hv : HasMoments μ v} {Z : Event W → Seq (Cols J)}
    (hs : Stable h (model Z) c) (hr : Predicts μ p (model Z) (actual hv)) :
    Accurate μ v p Z := by
  intro ε he
  filter_upwards [hp.uniform_loss hs hr he] with l hl
  exact (p l).graph_uniform hv Z hl


end Level

end Cells

end Subthree.Frob
