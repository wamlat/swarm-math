import Subthree.TreeEvaluation

/-! When all slots on one branch have been used, its response has a single column equal to the evaluated vector. -/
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
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {P : Finset A} {Q : Finset B} {S : Finset (A ⊕ B)}

variable [Nonempty H]
  {T₀ : Matrix I (J × K) ℝ} {L₀ : Matrix J (A → H) ℝ} {R₁ : Matrix K (B → H) ℝ}
  {X : A → W → Vec H} {Y : B → W → Vec H}

def repeatCol (P : Type) (v : Vec J) : Matrix J P ℝ := Matrix.of fun j _ => v j ()

omit [Fintype W] [Fintype J] in
lemma response_full (L : Matrix J (A → H) ℝ) (X : A → W → Vec H) (w : W) :
    response L X univ w = repeatCol _ (evaluate L X w) := by
  ext j p
  change (slice L univ * partialWord X univ w) (j,p) () = (evaluate L X w) j ()
  rw [evaluate,Matrix.mul_apply,Matrix.mul_apply,← (allKeys A H).sum_comp]
  apply sum_congr rfl
  intro u _
  change slice L univ (j,p) (pick univ u) * partialWord X univ w (pick univ u) () = _
  rw [slice_output,partial_pick,Slots.output,Matrix.of_apply]
  rfl

lemma full_card (A H : Type) [Fintype A] [DecidableEq A] [Fintype H] :
    Fintype.card (Key (univ : Finset A)ᶜ H) = 1 := by simp [Key]

end Fork

end Localize

end Residual

end Subthree.Frob
