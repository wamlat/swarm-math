import Subthree.RootedPathSuppression

/-! Simultaneous recursion and moment recovery for all prescribed test arrays. -/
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

structure Fits (D : Trajectory μ p ρ) (T : TestArray μ) : Prop where
  regular : Dominated ρ (D.read (momentCell T.X T.Y))
  primitive : Dominated ρ (D.read (cumulantCell T.X T.Y))
  matched : ∀ n (a b : (p n).Label),
    Tendsto (actual T.X T.Y ((p n).event a) ((p n).event b)) U
      (𝓝 (∫ z in D.atom n a b, D.atLimit (momentCell T.X T.Y) z ∂ρ))

theorem TestArray.fits [IsFiniteMeasure ρ] {T : TestArray μ} (h : T.ready p) :
    Fits D T :=
  ⟨D.dominated (moment_regular _ _) h.full,D.dominated (cumulant_regular _ _) h.core,
    actual_atom D _ _ h.full⟩

variable {ι : Type} [Countable ι]

theorem common_set [IsFiniteMeasure ρ] (T : ι → TestArray μ) (h : ∀ i, (T i).ready p) :
    (∀ i, Fits D (T i)) ∧
      ∀ᵐ z ∂ρ, ∀ i, Identity D (T i).X (T i).Y (T i).a z :=
  ⟨fun i => TestArray.fits D (h i),ae_all_iff.mpr fun i => recursion_ae D _ _ (h i)⟩

end Subthree.Frob.Tensor.Rooted
