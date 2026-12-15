import Subthree.CountSample

/-! The conditional formula uses the very same signed approximation as the finite graph. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
open Tensor.Rooted
variable [StandardBorelSpace Ω] [Nonempty Ω] {p : ℕ → Level W}
  [∀ i, DecidableEq (W i)]
variable {D : Series μ n} {V : Paths Ω}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Series.Forecasts.converges (q : D.Forecasts p) (hn : Tendsto n U atTop)
    (h : Captures (D.source hn) Y V.data) (m : ℕ) (j : Bool) :
    Converges (draws μ) (Lists.paired (D.batch m j).raw)
      (fun x => q.estimate V m j (Loeb.project p x,Y x)) := by
  have ht (a : D.Index) : Converges (draws μ) (Lists.paired (D.term a).raw)
      (fun x => readout (V.data (Y x)) (D.code a) - q.g a (Loeb.project p x)) := by
    filter_upwards [(Series.observed hn h a).conv,q.pred a] with x hx hy
    exact hx.sub hy
  filter_upwards [ae_all_iff.mpr ht] with x hx
  exact tendsto_finsetSum (f := fun a i =>
    (D.batch m j).c a * ((D.batch m j).term a).raw i (x.val i).1 (x.val i).2)
    univ fun a _ => tendsto_const_nhds.mul (hx ⟨m,j,a⟩)

end Subthree.Frob.Prefix
