import Subthree.ChaosSecondAverage

/-! Uniform second moment transfer for finite tensor expansions on the standardized hierarchy. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {d : ℕ}
variable {S : Type} [Fintype S] {ds : S → ℕ}

theorem second_limit
    (h : ∀ A : Type, ∀ [Fintype A] [DecidableEq A] [Nonempty A], Standard A μ y z n δ L)
    (ds : S → ℕ) (b : ℝ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in U,
      ∀ (B : Coordinates (finiteSplit μ (L l) i) (y i) (z i) (n i) δ)
        {R : Type} [Fintype R] (F : (L l).Label → Vec (I i ⊕ J i) → Vec R),
        (∀ a, Expansion ds b (F a)) →
        (finiteSplit μ (L l) i).law.mean (fun a => B.secondError a (F a)) < ε := by
  let c := (Fintype.card S : ℝ)^2 * b^2
  have hp : 0 < c+1 := by unfold c; positivity
  have ht (s t : S) := mean_deviation h (ds s + ds t) (div_pos he hp)
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr (ht s)] with l hl
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr (hl s)] with i hi B R _ F hf
  apply (B.second_average hf (fun s t => hi s t B (fun _ _ => 1)
    (fun _ _ => by norm_num))).trans_lt
  change c * (ε/(c+1)) < ε
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  linarith only [he]

end Subthree.Frob.Residual.Retain
