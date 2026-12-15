import Subthree.LoebSummableError

/-! Summable bounds for finite graph approximations imply mean-square convergence on almost every conditional fibre. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Types p × Ω → ℝ}
  {K : ∀ i, W i → ℝ} {g : Point W → ℝ} {b : ℝ}

theorem fibre_limit (hy : AEMeasurable Y (pairLaw μ))
    {D : ℕ → ∀ i, Pair W i → ℝ} {G : ℕ → Types p × Ω → ℝ} {d : ℕ → ℝ}
    (hm : ∀ n, Measurable (G n))
    (hl : ∀ n, Converges (draws μ) (D n) fun x => G n (project p x,Y x))
    (hd : Summable d)
    (hb : ∀ n, ∀ᶠ i in U, (draws μ i).mean (fun w => D n i w ^ 2) ≤ d n) :
    ∀ᵐ z ∂typesLaw μ p, Tendsto (fun n => second (kernel μ p Y z) (fun ω => G n (z,ω)))
      atTop (𝓝 0) := by
  have hc (n) : Converges (draws μ) (fun i w => D n i w ^ 2)
      (fun x => G n (project p x,Y x) ^ 2) := (hl n).mono fun _ hx => hx.pow 2
  have ha n : ∀ᶠ i in U, (draws μ i).mean (fun w => |D n i w ^ 2|) ≤ d n := by
    simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using hb n
  have ht n := conditional_error hy ((hm n).pow_const 2) ((hc n).integrable (ha n))
  refine summable_error (fun n => (ht n).1) (fun n z => integral_nonneg fun _ => sq_nonneg _)
    (hd.mul_left 2) (fun n => ?_)
  exact (ht n).2.le.trans ((hc n).budget (ha n))

end Subthree.Frob.Loeb
