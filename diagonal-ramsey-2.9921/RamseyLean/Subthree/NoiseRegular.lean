import Subthree.RegressorTest

/-! Use the fourth and eighth directional moments to put the partition error into the polar test. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

def noiseMoments (η B : ℝ) := noiseBound η B 2 + noiseBound η B 4

omit [DecidableEq W] in
lemma noiseMoments_nn (he : 0 < η) (B : ℝ) : 0 ≤ noiseMoments η B :=
  add_nonneg (noiseBound_nn he B 2) (noiseBound_nn he B 4)

lemma noise_regular (h : Directional μ (noise μ t x) (η*n))
    (hn : 0 < n) (he : 0 < η) (hx : ∀ i, ‖x i‖ ≤ B) :
    Quad.Fit μ (noise μ t x) n (2*B) (noiseMoments η B) ∧
      n^4*gramMoment μ (noise μ t x) 8 ≤ noiseMoments η B := by
  have hl := noise_length μ t hx
  exact ⟨⟨hn,hl,(directional_gram h hn he hl 2).trans
    (le_add_of_nonneg_right (noiseBound_nn he B 4))⟩,
    (directional_gram h hn he hl 4).trans
      (le_add_of_nonneg_left (noiseBound_nn he B 2))⟩


end Localize

end Residual

end Subthree.Frob
