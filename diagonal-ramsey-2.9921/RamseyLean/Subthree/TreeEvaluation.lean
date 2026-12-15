import Subthree.TreePartial

/-! Evaluating all slots first evaluates each branch and then the central bilinear map. -/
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

omit [Fintype W] [Nonempty H] [Fintype I] in
lemma evaluate_tree (T : Matrix I (J × K) ℝ) (L : Matrix J (A → H) ℝ) (R : Matrix K (B → H) ℝ)
    (X : A → W → Vec H) (Y : B → W → Vec H) (i : W) :
    evaluate (tree T L R) (Sum.elim X Y) i = act T (evaluate L X i) (evaluate R Y i) := by
  rw [evaluate,evaluate,evaluate,act,← kron_product,← Matrix.mul_assoc]
  ext j l
  cases l
  rw [Matrix.mul_apply,Matrix.mul_apply,← (joinInput A B H).sum_comp]
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  have hh : word (fun a => Sum.elim X Y a i) (joinInput A B H (u,v)) () =
      prodVec (word fun a => X a i) (word fun b => Y b i) (u,v) () := by
    rw [word,Tensor.vec,Matrix.of_apply,Fintype.prod_sum_type]
    rfl
  rw [hh]
  rfl

end Fork

end Localize

end Residual

end Subthree.Frob
