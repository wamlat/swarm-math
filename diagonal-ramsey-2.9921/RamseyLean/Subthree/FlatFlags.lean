import Subthree.FlatCoordinates

/-! A threshold event on each coordinate gives a binary list with bounded length and rare labels. -/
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

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

def hit (x : W → Vec I) (ε : ℝ) (v : Vec I) (i : W) : ℝ :=
  if ε ≤ ⟪v,x i⟫ then 1 else 0

def flags (x : W → Vec I) (ε : ℝ) (u₁ : J → Vec I) (i : W) (j : J) :=
  hit x ε (u₁ j) i

omit [Fintype W] in
lemma hit_mem (x : W → Vec I) (ε : ℝ) (v : Vec I) (i : W) :
    0 ≤ hit x ε v i ∧ hit x ε v i ≤ 1 := by
  unfold hit
  split <;> norm_num

omit [Fintype W] in
lemma hit_sq (he : 0 < ε) (x : W → Vec I) (v : Vec I) (i : W) :
    ε^2*hit x ε v i ≤ ⟪v,x i⟫^2 := by
  unfold hit
  split
  · next h => rw [mul_one]; exact pow_le_pow_left₀ he.le h _
  rw [mul_zero]
  exact sq_nonneg _

lemma rare (he : 0 < ε) (hx : Prior μ x n d b a C) {v : Vec I} (hv : ‖v‖ = 1) :
    μ.mean (hit x ε v) ≤ (b/ε^2)/n := by
  have hh := μ.mean_mono (hit_sq he x v)
  simp only [Weights.mean_scale] at hh
  have hu := hx.variance v
  simp only [hv,one_pow,mul_one,real_inner_comm v] at hu
  rw [div_right_comm,le_div_iff₀' (by positivity : 0 < ε^2)]
  exact hh.trans hu

lemma length_bound (he : 0 < ε) (hu : Axial u₁) (hx : Prior μ x n d b a C) (i : W) :
    ∑ j, flags x ε u₁ i j ≤ (d/ε^2)*n := by
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : 0 < ε^2),mul_sum]
  exact (sum_le_sum (fun j _ => hit_sq he x (u₁ j) i)).trans
    ((bessel hu _).trans (hx.size i))

end Flat

end Residual

end Subthree.Frob
