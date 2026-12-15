import Subthree.AmplifyingTensor

/-! Only four section estimates are needed, two in each orientation of the original form. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable [DecidableEq H] [Nonempty H] {E : I ↪ H} {F : J ↪ H}
  {v : W → Vec J} {u₀ : W → Vec K} {C₀ : ℝ} {G : ℕ → ℝ}

variable (h : Localize.Prepared μ x y n D ξ K₁)

structure Weak (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (a : ℝ) : Prop where
  first : strength μ (family μ n x y x) x ≤ a
  second : strength μ (family μ n y x x) y ≤ a
  next : strength μ (family μ n x y x) (firstStep μ n x y) ≤ a
  last : strength μ (family μ n y x x) (secondStep μ n x y) ≤ a

lemma reverse_bound (he : strength μ (family μ n x y x) w ≤ a) :
    strength μ (family μ n x x y) w ≤ a :=
  (strength_flip μ n x w y x).trans_le he

include h in
lemma amplifier_cuts (E : I ↪ H) (F : J ↪ H) (hw : Weak μ n x y a) {L κ : ℝ}
    (hc : smallPrice K₁ a ≤ κ*n/L) :
    MonoCuts μ (amplifier μ n x y E F) (leaves μ n x y E F) colors n L κ := by
  unfold amplifier leaves
  refine tree_cuts h.base (padded_small E F (reverse_bound hw.first) hw.second)
    (padded_small E E hw.first hw.next) ?_ ?_ hc
  · simp only [padded_eval]
    exact reverse_bound hw.next
  · simp only [padded_eval]
    exact hw.last

end Fork

end Localize

end Residual

end Subthree.Frob
