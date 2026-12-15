import Subthree.RunWickBudget

/-! At every sufficiently fine ancestor level, all fixed positive truncations pass the projection estimate before clipping. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos

theorem MixedHierarchy.likelihood_cut (ht : t ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ m : ℕ, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      Residual.Retain.Top
        ((projectedTrial B.proj t (likelihoodTrial (G.nested hkl) B t (m+1))).error j)
        ((R.pwr i:ℝ)^2) (ε/4) := by
  filter_upwards [G.linear_near (show 0 < ε/16 by positivity)] with k hk m
  have hd (d : Chaos.Label) : 2 ≤ d.2 + (d.1+2-d.2) := by omega
  have hz (d : Chaos.Label) := G.invisible k (hd d) (higherTolerance_pos t m he)
  filter_upwards [hk,(eventually_all_finset (higher m)).mpr (fun d _ => hz d)] with l hl hv
  intro hkl
  filter_upwards [hl hkl,(eventually_all_finset (higher m)).mpr
    (fun d du => hv d du hkl)] with i hi hu B
  exact Run.likelihood_cut _ B ht he (hi B).le (fun d du => hu d du B)

end Subthree.Run
