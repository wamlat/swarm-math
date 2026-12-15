import Subthree.LoebConditionalGaussian

/-! Joint normality on the common conditional law for the Gaussian parts of the two colours. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}

theorem ThreePieces.joint_normal (h : R.ThreePieces E F Z) {d : JointSample R}
    (hd : d.prepared Z) : ∀ᵐ u ∂d.ρ, JointNormal (d.law E Z u) d.gauss :=
  (h.gaussian_moments hd).mono fun _ hu => hu.normal

theorem ThreePieces.normal_realization (h : R.ThreePieces E F Z)
    {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {ι : Type} [Countable ι] (q : ι → Level R.Row)
    (V : Point (Pair R.Row) → A) (hv : AEMeasurable V (pairLaw R.rowWeights)) :
    ∃ (p : ℕ → Level R.Row) (hp : Monotone p),
      let d := JointSample.extend hp hv
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      d.prepared Z ∧
      Integrable (d.cov E Z) d.ρ ∧
      0 ≤ (∫ u, d.cov E Z u ∂d.ρ) ∧
      ∀ᵐ u ∂d.ρ, JointNormal (d.law E Z u) d.gauss := by
  obtain ⟨p,hp,hq,hd,_⟩ := h.conditional_gaussian_moments q V hv
  let d := JointSample.extend hp hv
  exact ⟨p,hp,hq,hd,(d.covariance E Z).1,
    cross_nonneg p (R.regularScore E) (d.grams E Z),h.joint_normal hd⟩

end Subthree.Run
