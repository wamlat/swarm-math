import Subthree.LeafOperator

/-! A partial evaluation with one active input agrees entry by entry with a section of the trilinear form. -/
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
variable [Nonempty H]
  {L₀ : Matrix J (Bool → H) ℝ} {R₁ : Matrix K (Bool → H) ℝ}
  {X Y : Bool → W → Vec H} {S : Finset (Bool ⊕ Bool)}

omit [Fintype W] [Fintype H] [Nonempty H] in
lemma solo_word (Y : Bool → W → Vec H) (w : W) (c : Bool) (v : H) :
    partialWord Y {c} w (solo c H v) () = Y c w v () := by
  have hh : solo c H v = pick {c} (fun _ => v) := one_pick (P := {c}) rfl (fun _ => v)
  rw [hh,partial_pick,prod_singleton]

omit [Fintype J] in
lemma node_response (μ : Weights W) (n : ℝ) (y : W → Vec J)
    (X Y : Bool → W → Vec H) (c : Bool) (w : W) (j : J) (v : H) :
    response (node μ n y X) Y {c} w j (other c H v) =
      sectionMat μ n (X c) y (X (!c)) (Y c w) j v := by
  change (slice (node μ n y X) {c} * partialWord Y {c} w) (j,other c H v) () =
    ((form μ n (X c) y (X (!c)))ᵀ * Y c w) (j,v) ()
  rw [Matrix.mul_apply,Matrix.mul_apply,← (solo c H).sum_comp]
  apply sum_congr rfl
  intro s _
  rw [solo_word]
  exact congrArg (fun r => r * Y c w s ()) (node_slice μ n y X c (j,v) s)

end Fork

end Localize

end Residual

end Subthree.Frob
