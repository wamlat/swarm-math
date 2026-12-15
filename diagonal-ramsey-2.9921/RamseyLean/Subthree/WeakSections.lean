import Subthree.AmplifierMoments

/-! Failure of both large-section alternatives bounds the four relevant fourth powers at a common threshold. -/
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

def cap (G : ℕ → ℝ) := max 1 (max (G 4) (G 6))

lemma cap_pos (G : ℕ → ℝ) : 0 < cap G := zero_lt_one.trans_le (le_max_left _ _)

lemma small_strength {A : K → Matrix J I ℝ} (he : ¬ Large μ A n (cap G) η)
    (hw : Envelope μ w G) : strength μ A w ≤ n*η := by
  apply le_of_not_gt
  intro hh
  exact he ⟨w,(hw 4).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hw 6).trans ((le_max_right _ _).trans (le_max_right _ _)),hh⟩

include h in
lemma weak_of_not (hx : Envelope μ x G) (hy : Envelope μ y G)
    (he : ¬ Alternative μ x y n (cap (familyEnvelope K₁ G)) η) :
    Weak μ n x y (n*η) := by
  obtain ⟨h₁,h₂⟩ := not_or.mp he
  exact ⟨small_strength h₁ (enlarge (enlarge hx K₁) K₁),
    small_strength h₂ (enlarge (enlarge hy K₁) K₁),
    small_strength h₁ (enlarge (first_envelope h hx hy) K₁),
    small_strength h₂ (second_envelope h hx hy)⟩

end Fork

end Localize

end Residual

end Subthree.Frob
