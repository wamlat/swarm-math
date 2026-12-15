import Subthree.StackRowMaps

/-! Express a two-block interaction as the energy of a linear image of a shorter coefficient. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

def loadRow (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (hb : B ⊆ S) :=
  stack μ (fun w => fixLeft (slice Z S) (cutKeys hb I) (oneRow t B w))

lemma load_norm (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (hb : B ⊆ S) (v : Vec (Key (S \ B) I)) :
    ‖loadRow μ t Z hb*v‖^2 =
      μ.mean (fun w => ‖slice Z S * weave S B (oneRow t B w) v‖^2) := by
  rw [loadRow,stack_box]
  simp only [weave_box hb]

lemma split_eq (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (hb : B ⊆ S) (n : ℕ) :
    splitCost μ t S B (slice Z S) n =
      energy (draws n μ) (fun l => loadRow μ t Z hb * rows t (S \ B) n l) := by
  simp only [splitCost,energy,load_norm,interaction]

lemma load_energy (hb : B ⊆ S) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : Op (slice Z B) c) (h₂ : Op (slice Z (S \ B)) c)
    (hp : gramMoment μ (oneRow t B) 2 ≤ d^2)
    (hq : gramMoment μ (oneRow t (S \ B)) 2 ≤ d^2) :
    energy μ (fun w => loadRow μ t Z hb * oneRow t (S \ B) w) ≤ (c*d)^2 := by
  simp only [energy,load_norm]
  rw [Weights.mean_comm]
  exact independent_weave hb hc hd h₁ h₂ hp hq

end Slots

end Subthree.Frob
