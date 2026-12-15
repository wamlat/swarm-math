import Subthree.LoebRenameWords

/-! Conditional moments on the common full set, now including the empty product. -/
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

structure Good (X Z : Side μ I J) (hp : Monotone p) (Y : Point (Pair W) → Ω)
    (H : J → Ω → ℝ) (z : Types p) : Prop where
  live : (path μ hp).Live z
  valid : Valid X Z hp Y H z

theorem Prepared.good [Countable J] (hp : Monotone p) (ht : Prepared X Z p)
    (h : Reads X Z Y H) : ∀ᵐ z ∂typesLaw μ p, Good X Z hp Y H z := by
  filter_upwards [(path μ hp).live_ae,ht.valid hp h] with z hz hw
  exact ⟨hz,hw⟩

theorem Good.moment (h : Good X Z hp Y H z) (s : A → J) :
    Integrable (monomial H s) (kernel μ p Y z) ∧
      (∫ ω, monomial H s ω ∂kernel μ p Y z) =
        (path μ hp).atLimit (momentCell (X.take s) (Z.take s)) z := by
  cases isEmpty_or_nonempty A with
  | inr ha =>
    obtain ⟨hi,hm,_⟩ := h.valid.recursion s (Classical.choice ha)
    exact ⟨hi,hm⟩
  | inl ha =>
    rw [empty_path _ _ _ h.live]
    have he : monomial H s = fun _ => 1 := by funext ω; simp [monomial]
    rw [he]
    exact ⟨integrable_const _,by simp⟩

end Subthree.Frob.Loeb
