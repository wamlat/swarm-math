import Subthree.PaddedNode

/-! Transfer the two section bounds and the moment and energy estimates to a padded branch. -/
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

lemma padded_small (E : J ↪ H) (F : K ↪ H)
    (hv : strength μ (family μ n y x z) v ≤ a)
    (hu : strength μ (family μ n z x y) u₀ ≤ a) :
    SmallBranch μ (padded μ n x y z E F) (args E F v u₀) a := by
  apply small_node
  intro c
  cases c
  · exact (padded_quartic μ n y v x z E F).trans_le hv
  · exact (padded_quartic μ n z u₀ x y F E).trans_le hu

omit [Nonempty H] in
lemma args_moment (E : I ↪ H) (F : J ↪ H) (hx : Envelope μ x G) (hy : Envelope μ y G)
    (i : Bool) : Envelope μ (args E F x y i) G := by
  cases i
  · exact pad_envelope E hx
  · exact pad_envelope F hy

omit [Nonempty H] in
lemma args_energy (E : I ↪ H) (F : J ↪ H) (hx : energy μ x ≤ a) (hy : energy μ y ≤ a)
    (i : Bool) : energy μ (args E F x y i) ≤ a := by
  cases i
  · exact (pad_energy E μ x).trans_le hx
  · exact (pad_energy F μ y).trans_le hy

end Fork

end Localize

end Residual

end Subthree.Frob
