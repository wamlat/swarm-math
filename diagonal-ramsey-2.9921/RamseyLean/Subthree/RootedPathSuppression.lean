import Subthree.RootedAtomLimit

/-! Pointwise vanishing under the strict growth condition and the three-slot criterion. -/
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
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}
variable (D : Trajectory μ p ρ)
variable (X Y : Side μ I A)

lemma Trajectory.limit_zero (hz : ∀ P i j, H P i j = 0) (z : Z) : D.atLimit H z = 0 := by
  unfold atLimit pointLimit read
  simp only [hz]
  exact tendsto_const_nhds.liminf_eq

theorem growth_zero [Nonempty A] {b : A → ℝ}
    (hg : ∀ a, Growth μ (component X.X a) (b a))
    (hb : ∑ a, b a < 2 * ((Fintype.card A:ℝ) - 1)) (z : Z) :
    D.atLimit (cumulantCell X Y) z = 0 :=
  D.limit_zero (fun P => cumulant_zero X Y P hg hb) z

theorem three_zero {G : Finset A} (hc : 3 ≤ G.card)
    (hg : ∀ a, Growth μ (component X.X a) (if a ∈ G then 1 else 2)) (z : Z) :
    D.atLimit (cumulantCell X Y) z = 0 :=
  D.limit_zero (fun P => three_gaussians X Y P hc hg) z

end Subthree.Frob.Tensor.Rooted
