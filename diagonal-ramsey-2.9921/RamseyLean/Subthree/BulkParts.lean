import Subthree.BulkThreshold

/-! A pair of one-sided column estimates suffices for the integrated quadratic error. -/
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

theorem parts (hn : 0 < n) (hk : 1 ≤ K) (hd : 0 ≤ D) (hD : 2*D ≤ n*e^2)
    (ht : (a+log (n^2))*C ≤ n*e^4)
    {Z : W → V → ℝ} (hY : ∀ i, Cap ν (Y i) n C a) (hZ : ∀ i, Cap ν (Z i) n C a)
    (hb : ∀ i, 0 < σ.mass i → ∀ y, X i y ^ 2 ≤ D)
    (hs : ∀ i, 0 < σ.mass i → ∀ y, 0 < g y → Y i y ≤ e^4 → Z i y ≤ e^4 → |X i y| ≤ e^3) :
    Exceptions σ ν g X n e K := by
  let F := fun i y => excess n C a (Y i) y + excess n C a (Z i) y
  have hF (i y) : 0 ≤ F i y := add_nonneg (exp_pos _).le (exp_pos _).le
  have hu (i) : ν.mean (F i) ≤ 2 := by
    unfold F
    rw [Weights.mean_add]
    exact (add_le_add (hY i).unit (hZ i).unit).trans_eq (by norm_num)
  refine ⟨fun i y => D/n^2 * F i y,
    fun i y => mul_nonneg (by positivity) (hF i y),?_,?_⟩
  · have hh : avg σ ν (fun i y => D/n^2 * F i y) ≤ D/n^2 * 2 := by
      apply σ.mean_le
      intro i
      rw [Weights.mean_scale]
      exact mul_le_mul_of_nonneg_left (hu i) (by positivity)
    apply (mul_le_mul_of_nonneg_left hh hn.le).trans
    rw [show n * (D/n^2 * 2) = 2*D/n by field_simp]
    exact ((div_le_iff₀' hn).mpr hD).trans (le_mul_of_one_le_left (sq_nonneg _) hk)
  intro i hi y hy
  by_cases h : |X i y| ≤ e^3
  · exact Or.inl h
  right
  have hc := (hY i).pos
  have hl := (le_div_iff₀ hc).mpr ht
  have hv : n^2 ≤ F i y := by
    rcases le_or_gt (Y i y) (e^4) with hu|hu
    · have hw := lt_of_not_ge (fun hw => h (hs i hi y hy hu hw))
      exact (large_excess hn hc hl hw).trans (le_add_of_nonneg_left (exp_pos _).le)
    exact (large_excess hn hc hl hu).trans (le_add_of_nonneg_right (exp_pos _).le)
  exact (hb i hi y).trans ((div_mul_cancel₀ D (by positivity : n^2 ≠ 0)).symm.trans_le
    (mul_le_mul_of_nonneg_left hv (by positivity)))


end Bulk

end Subthree
