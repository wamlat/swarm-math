import Subthree.CountConvergence

/-! A cubic geometric error budget makes the squared conditional errors eventually smaller than the squared scale. -/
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

omit [∀ i, DecidableEq (W i)] in
theorem fast_fibre (hy : AEMeasurable Y (pairLaw μ))
    {K : ℕ → ∀ i, Pair W i → ℝ} {G : ℕ → Types p × Ω → ℝ}
    (hm : ∀ m, Measurable (G m))
    (hl : ∀ m, Converges (draws μ) (K m) fun x => G m (Loeb.project p x,Y x))
    (hb : ∀ m, ∀ᶠ i in U, (draws μ i).mean (fun w => K m i w ^ 2) ≤ speed m ^ 3) :
    ∀ᵐ z ∂typesLaw μ p, ∀ᶠ m in atTop,
      second (kernel μ p Y z) (fun ω => G m (z,ω)) < speed m ^ 2 := by
  let f (m i : ℕ) (w : Pair W i) := (speed m)⁻¹ * K m i w
  let g (m : ℕ) (w : Types p × Ω) := (speed m)⁻¹ * G m w
  have hc m : Converges (draws μ) (f m) fun x => g m (Loeb.project p x,Y x) :=
    (hl m).mono fun _ hh => tendsto_const_nhds.mul hh
  have hd : Summable speed := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have he m : ∀ᶠ i in U, (draws μ i).mean (fun w => f m i w ^ 2) ≤ speed m := by
    filter_upwards [hb m] with i hi
    simp only [f,mul_pow,inv_pow,Weights.mean_scale]
    rw [inv_mul_le_iff₀ (pow_pos (speed_pos _) _)]
    exact hi.trans_eq (pow_succ _ 2)
  filter_upwards [fibre_limit (p := p) (Y := Y) (D := f) (G := g) hy
    (fun m => measurable_const.mul (hm m)) hc hd he] with z hz
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with m h
  simp only [second,g,mul_pow,inv_pow,integral_const_mul] at h
  rwa [inv_mul_lt_iff₀ (pow_pos (speed_pos _) _),mul_one] at h

end Subthree.Frob.Prefix
