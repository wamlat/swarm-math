import Subthree.LoebGaussianMoments

/-! Every prepared choice of row observations gives the two Gaussian remainders their joint conditional moment law. -/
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

def JointSample.prepared (d : JointSample R) (Z : Projector R.Row) :=
  Prepared (R.side Z) (R.side Z) d.levels

theorem ThreePieces.gaussian_moments (h : R.ThreePieces E F Z) {d : JointSample R}
    (hd : d.prepared Z) :
    ∀ᵐ z ∂d.ρ, GaussianMoments (d.law E Z z) d.gauss := by
  have ht := Prepared.good d.nested hd (d.grams E Z)
  filter_upwards [ht] with z hz
  exact hz.gaussian (fun j => (h.regime j).diffuse) (fun j => h.gram_growth j)

def JointSample.extend (hp : Monotone p)
    {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {V : Point (Pair R.Row) → A} (hv : AEMeasurable V (pairLaw R.rowWeights)) :
    JointSample R := ⟨p,hp,A,V,hv⟩

theorem ThreePieces.conditional_gaussian_moments (h : R.ThreePieces E F Z)
    {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {ι : Type} [Countable ι] (q : ι → Level R.Row)
    (V : Point (Pair R.Row) → A) (hv : AEMeasurable V (pairLaw R.rowWeights)) :
    ∃ (p : ℕ → Level R.Row) (hp : Monotone p),
      let d := JointSample.extend hp hv
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧ d.prepared Z ∧
      ∀ᵐ z ∂d.ρ, GaussianMoments (d.law E Z z) d.gauss := by
  obtain ⟨p,hp,hq,ht⟩ := Loeb.prepare (R.side Z) (R.side Z) q
  let d : JointSample R := ⟨p,hp,A,V,hv⟩
  have hd : d.prepared Z := ht p (Eventually.of_forall fun _ => le_rfl)
  exact ⟨p,hp,hq,hd,h.gaussian_moments hd⟩

end Subthree.Run
