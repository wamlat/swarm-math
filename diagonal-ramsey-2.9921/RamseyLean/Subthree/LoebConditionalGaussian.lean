import Subthree.LoebJointGaussian

/-! On a common full set of row types, all finite real linear combinations are normal. -/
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

theorem Prepared.normal [Countable J] (hp : Monotone p) (ht : Prepared X Z p)
    (h : Reads X Z Y H) (hd : ∀ j, Diffuse μ (component X.X j))
    (hg : ∀ j, Growth μ (component X.X j) 1) :
    ∀ᵐ z ∂typesLaw μ p, JointNormal (kernel μ p Y z) H :=
  (ht.good hp h).mono fun _ hz => (hz.gaussian hd hg).normal

theorem Prepared.suppressed [Countable J] (hp : Monotone p) (ht : Prepared X Z p)
    (h : Reads X Z Y H) :
    ∀ᵐ z ∂typesLaw μ p, MomentLaw (kernel μ p Y z) H ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (s : A → J) (b : A → ℝ),
        (∀ a, Growth μ (component X.X (s a)) (b a)) →
        (∑ a, b a) < 2 * ((Fintype.card A:ℝ) - 1) →
        cumulant (kernel μ p Y z) H s = 0 := by
  filter_upwards [ht.good hp h] with z hz
  exact ⟨hz.law,fun _ _ _ _ s _ => hz.strict s⟩

end Subthree.Frob.Loeb
