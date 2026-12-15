import Subthree.AmplifierCuts

/-! Bound the full tensor, all its nonempty flattenings and the sizes of the four inputs by a single constant. -/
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

def scale (D K : ℝ) := max (max D (K*D^2)) (max (K^2*D) (K^3))

include h

lemma amplifier_norm (E : I ↪ H) (F : J ↪ H) :
    ‖amplifier μ n x y E F‖ ≤ scale D K₁*n := by
  have hl := padded_branch h.base E F
  have hr := padded_branch h.base.rotate E E
  exact (tree_bound hl.whole hr.whole h.level.le h.form_primary).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h.first.power.le)

lemma amplifier_op (E : I ↪ H) (F : J ↪ H) (S : Finset (Bool ⊕ Bool)) (hs : S.Nonempty) :
    Op (slice (amplifier μ n x y E F) S) (scale D K₁) :=
  Op.weaken (tree_operator h.base (padded_branch h.base E F) (padded_branch h.base.rotate E E)
    S hs) ((le_max_right _ _).trans (le_max_right _ _))

omit [Nonempty H] in
lemma amplifier_energy (E : I ↪ H) (F : J ↪ H) (j : Bool ⊕ Bool) :
    energy μ (leaves μ n x y E F j) ≤ scale D K₁*n := by
  have he : D*n ≤ scale D K₁*n :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) h.first.power.le
  have hv : K₁*D^2*n ≤ scale D K₁*n :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) h.first.power.le
  cases j with
  | inl j => exact args_energy E F (h.first.energy.trans he) (h.last.energy.trans he) j
  | inr j => exact args_energy E E (h.first.energy.trans he) (h.first_length.trans hv) j

end Fork

end Localize

end Residual

end Subthree.Frob
