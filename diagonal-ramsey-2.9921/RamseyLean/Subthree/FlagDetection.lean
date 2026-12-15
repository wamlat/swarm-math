import Subthree.FlagFamily

/-! Each exceptional unit direction makes a positive contribution to its signed first moment. -/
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

lemma count_moment (μ : Weights W) (x : W → Vec I) (f : W → J → ℝ) :
    μ.avg (fun i j => matchesAt f f i j * kernel x i j) =
      ∑ l, ‖moment μ x (fun i => f i l)‖^2 := by
  simp only [moment_square,Weights.avg_rows,matchesAt,sum_mul]
  rw [sum_mean]
  apply congrArg μ.mean
  funext i
  exact (sum_mean μ (fun j l => f i l*f j l*kernel x i j)).symm

lemma large_moment (hn : 0 < n) (he : 0 < ε) {v : Vec I} (hv : ‖v‖ = 1)
    (hh : Large μ x n ε v) :
    ε^4 ≤ n^2*‖moment μ x (hit x ε v)‖^2 := by
  have ht : ε*μ.mean (hit x ε v) ≤ ⟪v,moment μ x (hit x ε v)⟫ := by
    rw [moment_test,← Weights.mean_scale]
    apply μ.mean_mono
    intro i
    unfold hit
    split <;> simp_all only [mul_zero,zero_mul,mul_one,one_mul,le_refl]
  have hu := inner_le v (moment μ x (hit x ε v))
  rw [hv,one_mul] at hu
  have hk : ε^2 ≤ n*‖moment μ x (hit x ε v)‖ := by
    rw [sq]
    apply (mul_le_mul_of_nonneg_left hh he.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ht.trans hu) hn.le
  simpa only [← pow_mul,mul_pow,show 2*2 = 4 by rfl] using
    pow_le_pow_left₀ (sq_nonneg ε) hk 2

lemma count_lb (hn : 0 < n) (he : 0 < ε) (hu : Axial u₁)
    (hh : ∀ j, Large μ x n ε (u₁ j)) :
    (Fintype.card J:ℝ)*ε^4 ≤ n^2*
      μ.avg (fun i j => matchesAt (flags x ε u₁) (flags x ε u₁) i j * kernel x i j) := by
  rw [count_moment,mul_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun j _ => large_moment hn he (hu.unit j) (hh j)

end Flat

end Residual

end Subthree.Frob
