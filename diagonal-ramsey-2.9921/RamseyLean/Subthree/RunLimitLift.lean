import Subthree.RunLimitData

/-! Assemble the lift with the original rows and columns and use the spectral event as its regularity predicate. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

open MeasureTheory Compare
open scoped ENNReal

variable (d : R.LimitData G) {φ : ℕ → ℕ}


def LimitData.lift (hφ : StrictMono φ) : Lift R where
  φ := φ
  sub := hφ
  R n := R.labeled G (φ n)
  U := d.X
  Ω := d.Ω
  M := d.Y
  C := d.C
  ρ := d.ρ
  prob := d.prob
  law := d.p
  Λ := d.Λ
  sig := d.sig
  a := d.a
  lists := d.w
  windows := d.W
  z := d.z
  gram n := d.gram (φ n)
  regular u := Nonempty (Marginal.Laws d.a (d.p u))
  tests _ := Poisson.Certificate d.a

lemma LimitData.calibrated (hφ : StrictMono φ) : (d.lift hφ).Calibrated :=
  ⟨congrFun d.prices.D true,congrFun d.prices.D false,
    congrFun d.prices.μ true,congrFun d.prices.μ false,d.prices.J true,d.prices.J false⟩

lemma LimitData.uses (hφ : StrictMono φ) : Numeric.Uses (d.lift hφ) Regular.cost :=
  ⟨d.prices.K true,d.prices.K false,d.off⟩

lemma LimitData.with_noise (hφ : StrictMono φ) :
    ∀ᵐ u ∂(d.lift hφ).ρ, Nonempty ((d.lift hφ).Noise u) := by
  change ∀ᵐ u ∂d.ρ, _
  filter_upwards [d.noise] with u hu
  obtain ⟨B,hi,he,hb,hf,hl⟩ := hu
  exact ⟨⟨B,hi,he,hb,hf,hl⟩⟩

end Subthree.Run
