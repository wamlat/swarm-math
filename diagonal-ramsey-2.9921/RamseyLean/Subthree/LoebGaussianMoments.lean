import Subthree.LoebFamilyLaw

/-! For a diffuse family with square-root growth, all conditional cumulants above order two vanish. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}
open scoped RealInnerProductSpace
variable {ι κ : Type} [Countable ι] [Countable κ]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J : Type}
  {X Z : Side μ I J} [Fintype A] [DecidableEq A]
variable {H : J → Ω → ℝ}
variable {hp : Monotone p} {z : Types p}

open Tensor

theorem Good.law (h : Good X Z hp Y H z) : MomentLaw (kernel μ p Y z) H where
  integrable s := (h.moment s).1
  expand s a := h.moment_cumulant s a

theorem Good.gaussian (h : Good X Z hp Y H z)
    (hd : ∀ j, Diffuse μ (component X.X j)) (hg : ∀ j, Growth μ (component X.X j) 1) :
    GaussianMoments (kernel μ p Y z) H where
  toMomentLaw := h.law
  mean j := (h.centered j (hd j)).2
  higher := by
    intro A _ _ s hs
    apply h.three s (G := univ) (by simpa using hs)
    intro a
    simp only [mem_univ,ite_true]
    exact hg _

end Subthree.Frob.Loeb
