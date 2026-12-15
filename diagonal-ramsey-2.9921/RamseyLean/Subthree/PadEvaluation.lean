import Subthree.PadRows

/-! Reading the active coordinates commutes with a trilinear evaluation and with fixing one input. -/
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

open Padded
variable [DecidableEq H] [DecidableEq U] {E : I ↪ H} {F : J ↪ U}

omit [Fintype W] in
lemma read_inner (E : I ↪ H) (x : W → Vec I) (v : Vec H) (i : W) :
    ⟪v,padRows E x i⟫ = ⟪slot E*v,x i⟫ :=
  (move_left (slot E) v (x i)).symm

lemma act_pad (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (E : J ↪ H) (F : K ↪ U) (v : Vec H) (w : Vec U) :
    act (form μ n x (padRows E y) (padRows F z)) v w =
      act (form μ n x y z) (slot E*v) (slot F*w) := by
  apply vec_ext
  intro u
  simp only [form_test,read_inner]

omit [Fintype I] in
lemma columns_eq {A B : Matrix I J ℝ} (h : ∀ v : Vec J, A*v = B*v) : A = B := by
  classical
  ext i j
  have hh := congrArg (fun X : Vec I => X i ()) (h (Tensor.vec fun k => if k = j then 1 else 0))
  simpa [Matrix.mul_apply,Tensor.vec] using hh

lemma section_pad (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (E : I ↪ H) (F : K ↪ U) (v : Vec H) :
    sectionMat μ n (padRows E x) y (padRows F z) v =
      sectionMat μ n x y z (slot E*v) * slot F := by
  apply columns_eq
  intro w
  rw [Matrix.mul_assoc,section_apply,section_apply,act_pad]

end Localize

end Residual

end Subthree.Frob
