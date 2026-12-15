import Subthree.GramColumns

/-! Positive semidefinite order and its preservation by all entrywise powers. -/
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

lemma schur_power (h : (Matrix.of R).PosSemidef) (p : ℕ) :
    (Matrix.of fun i j => R i j ^ p).PosSemidef := by
  induction p with
  | zero =>
    let z : W → Vec Unit := fun _ => vec (fun _ => 1)
    convert kernel_positive z using 1
    ext i j
    rw [Matrix.of_apply,Matrix.of_apply,kernel,entries]
    simp [z,Tensor.vec]
  | succ p ih =>
    simp only [pow_succ]
    exact ih.hadamard h

lemma schur_compare (hr : (Matrix.of R).PosSemidef) (hs : (Matrix.of S).PosSemidef)
    (h : (Matrix.of R - Matrix.of S).PosSemidef) (p : ℕ) :
    (Matrix.of (fun i j => R i j ^ p) - Matrix.of (fun i j => S i j ^ p)).PosSemidef := by
  induction p with
  | zero => simp only [pow_zero,sub_self]; exact Matrix.PosSemidef.zero
  | succ p ih =>
    have h₁ := ih.hadamard hr
    have h₂ := (schur_power hs p).hadamard h
    convert h₁.add h₂ using 1
    ext i j
    simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.hadamard_apply,pow_succ]
    ring

lemma gram_average (μ : Weights W) (h : (Matrix.of R).PosSemidef) : 0 ≤ μ.avg R := by
  obtain ⟨z,rfl⟩ := realize h
  rw [← mean_square]
  exact sq_nonneg _

theorem moment_compare (μ : Weights W) (hr : (Matrix.of R).PosSemidef)
    (hs : (Matrix.of S).PosSemidef) (h : (Matrix.of R - Matrix.of S).PosSemidef) (p : ℕ) :
    μ.avg (fun i j => S i j ^ p) ≤ μ.avg (fun i j => R i j ^ p) := by
  have hh := gram_average (R := fun i j => R i j ^ p - S i j ^ p) μ (schur_compare hr hs h p)
  simpa only [Weights.avg,mul_sub,sum_sub_distrib,sub_nonneg] using hh


end Residual

end Subthree.Frob
