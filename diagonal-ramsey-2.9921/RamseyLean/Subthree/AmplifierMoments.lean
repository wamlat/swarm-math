import Subthree.AmplifierNorms

/-! Iterate one dimension-free moment bound twice to cover both intermediate vectors. -/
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

def stepEnvelope (b : ℝ) (G : ℕ → ℝ) (p : ℕ) :=
  max (G p) ((b^2)^p*(G (2*p)+G (2*p)))

def familyEnvelope (b : ℝ) (G : ℕ → ℝ) := stepEnvelope b (stepEnvelope b G)

lemma enlarge (hx : Envelope μ x G) (b : ℝ) : Envelope μ x (stepEnvelope b G) :=
  hx.mono fun _ => le_max_left _ _

lemma act_envelope {A : Matrix I (J × K) ℝ}
    (hb : 0 < b) (ho : Op A b) (hy : Envelope μ y G) (hz : Envelope μ z G) :
    Envelope μ (fun i => act A (y i) (z i)) (stepEnvelope b G) := by
  intro p
  exact ((image_moment ho hb μ (productRows y z) p).trans
    (mul_le_mul_of_nonneg_left ((product_moment μ y z p).trans
      (add_le_add (hy _) (hz _))) (by positivity))).trans (le_max_right _ _)

include h

lemma first_envelope (hx : Envelope μ x G) (hy : Envelope μ y G) :
    Envelope μ (firstStep μ n x y) (stepEnvelope K₁ G) :=
  act_envelope h.level h.primary hx hy

lemma second_envelope (hx : Envelope μ x G) (hy : Envelope μ y G) :
    Envelope μ (secondStep μ n x y) (familyEnvelope K₁ G) :=
  act_envelope h.level h.secondary (enlarge hx K₁) (first_envelope h hx hy)

lemma amplifier_inputs (hx : Envelope μ x G) (hy : Envelope μ y G)
    (E : I ↪ H) (F : J ↪ H) :
    Inputs μ (amplifier μ n x y E F) (leaves μ n x y E F) n (scale D K₁) (stepEnvelope K₁ G) := by
  refine ⟨?_,amplifier_energy h E F,amplifier_norm h E F,amplifier_op h E F⟩
  rintro (j|j)
  · exact args_moment E F (enlarge hx K₁) (enlarge hy K₁) j
  · exact args_moment E E (enlarge hx K₁) (first_envelope h hx hy) j

end Fork

end Localize

end Residual

end Subthree.Frob
