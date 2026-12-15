import Subthree.LoebCentered

/-! Conditions on a joint law expressed without graph sequences or auxiliary tensor spaces. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H : J → Ω → ℝ)
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

structure MomentLaw : Prop where
  integrable : ∀ {A : Type} [Fintype A] (s : A → J), Integrable (monomial H s) ν
  expand : ∀ {A : Type} [Fintype A] [DecidableEq A] (s : A → J) (a : A),
    rawMoment ν H s =
      ∑ q ∈ choices a, cumulant ν H (subword s q) * rawMoment ν H (remainder s q)

structure GaussianMoments : Prop extends MomentLaw ν H where
  mean : ∀ j, (∫ ω, H j ω ∂ν) = 0
  higher : ∀ {A : Type} [Fintype A] [DecidableEq A] (s : A → J), 3 ≤ Fintype.card A →
    cumulant ν H s = 0

end Subthree.Frob.Loeb
