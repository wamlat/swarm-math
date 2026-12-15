import Subthree.BulkCompression

/-! Change the projection test to the pivot law by the finite Gibbs inequality. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

open Residual.Retain Residual.Localize
variable {A : Matrix W I ℝ} {B : Matrix I V ℝ} {P : Matrix I I ℝ}

lemma reweighted (ht : Signs.Bounds μ ν L n b C) (hn : 0 < n)
    (hd : Ent.Density ρ μ h) (hh : h + exp 1 ≤ a*√n)
    {M : Matrix I V ℝ} (ho : Op M 1) (hm : ‖M‖^2 ≤ n) :
    ρ.mean (fun i => ‖M*raw ν L n i‖^2) ≤ (a/Signs.exponent C)*√n := by
  have ha := Averaging.density_support hd
  have he := Ent.gibbs ha (fun i => Signs.exponent C * ‖M*raw ν L n i‖^2)
  rw [Weights.mean_scale] at he
  rw [div_mul_eq_mul_div,le_div_iff₀' (Signs.exponent_pos ht.pos)]
  exact (he.trans (sub_le_self _ zero_le_one)).trans
    ((add_le_add (Weighted.Pivot.relative hd ha) (projection_rows ht hn ho hm)).trans hh)

def columns (ρ : Weights W) (X : W → V → ℝ) (y : V) :=
  Pivot.scalar ρ fun i => X i y

lemma dual (ρ : Weights W) (ν : Weights V) (X : W → V → ℝ) :
    (analysis ν (columns ρ X))ᵀ = analysis ρ (fun i => Pivot.scalar ν (X i)) := by
  ext
  simp only [analysis,columns,Pivot.scalar,rows,Matrix.transpose_apply,Matrix.of_apply,
    Tensor.vec]
  ring

omit [Fintype W] in
lemma scaled (hn : 0 < n) (ν : Weights V) (L : W → V → ℝ) (a : ℝ) (i : W) :
    Pivot.scalar ν (fun y => a * L i y / n) = (a / √n) • raw ν L n i := by
  ext
  simp only [Pivot.scalar,raw,Tensor.vec,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [div_mul_div_comm,Real.mul_self_sqrt hn.le]
  ring


end Bulk

end Subthree
