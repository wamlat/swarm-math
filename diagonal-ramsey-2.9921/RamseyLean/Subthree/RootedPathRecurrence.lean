import Subthree.RootedPathLimit

/-! The limiting kernels satisfy the rooted moment recursion almost surely on the pair of types. -/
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

def Identity (a : A) (z : Z) :=
  D.atLimit (momentCell X Y) z =
    ∑ q ∈ choices a,
      D.atLimit (cumulantCell (X.left (Equiv.sumCompl q)) (Y.left (Equiv.sumCompl q))) z *
      D.atLimit (momentCell (X.right (Equiv.sumCompl q)) (Y.right (Equiv.sumCompl q))) z

theorem recursion_ae [IsFiniteMeasure ρ] {a : A} (h : Ready X Y a p) :
    ∀ᵐ z ∂ρ, Identity D X Y a z := by
  have hf := ae_all_iff.mpr fun q =>
    D.limit_ae (cumulant_regular _ _) (h.first q)
  have hg := ae_all_iff.mpr fun q =>
    D.limit_ae (moment_regular _ _) (h.rest q)
  filter_upwards [hf,hg,D.limit_ae (moment_regular _ _) h.full,D.error_ae h.error]
    with z hz hw hi he
  have ht := hi.sub (tendsto_finsetSum (choices a) (fun q _ => (hz q).mul (hw q)))
  exact sub_eq_zero.mp (tendsto_nhds_unique ht he)

end Subthree.Frob.Tensor.Rooted
