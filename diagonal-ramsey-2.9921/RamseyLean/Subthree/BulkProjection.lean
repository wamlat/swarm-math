import Subthree.BulkError

/-! Sufficient second moments and an integrated exceptional error for replacing the projected statistic. -/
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

def proj (u : W → Vec I) (q : V → Vec I) (i : W) (y : V) := ⟪u i,q y⟫

omit [Fintype V] [Fintype W] in
lemma approximate (he : 0 < e) {i : W} {y : V} (hen : 0 ≤ E i y)
    (hh : |X i y| ≤ e^3 ∨ X i y ^ 2 ≤ E i y) :
    |signal e u q i y ^ 2 - (X i y)^2| ≤ slack e X (proj u q) E i y := by
  have hr := radius_pos he q y
  rw [abs_sub_comm,signal]
  apply transfer (by positivity) (sq_pos_of_pos he)
  rcases hh with h|h
  · apply le_trans _ (le_add_of_nonneg_right hen)
    apply smooth_square hr (sq_nonneg _)
    exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans
      ((show (e^3)^2 = e^2*e^4 by ring).trans_le
        (mul_le_mul_of_nonneg_left (radius_lower e q y) (sq_nonneg e)))
  exact (smooth_crude _ hr).trans (h.trans (le_add_of_nonneg_left (by positivity)))

structure Approx (σ : Weights W) (ν : Weights V) (u : W → Vec I) (q : V → Vec I)
    (X : W → V → ℝ) (n e C K : ℝ) : Prop where
  row : ∀ i, ‖u i‖ ≤ C
  col : ∀ y, ‖q y‖ ≤ C
  mean : ν.mean (fun y => ‖q y‖^2) ≤ K*e^2
  energy : n*Mixed.err σ ν X ≤ K
  tail : n*Mixed.err σ ν (fun i y => X i y - proj u q i y) ≤ K*e^4

def Exceptions (σ : Weights W) (ν : Weights V) (g : V → ℝ)
    (X : W → V → ℝ) (n e K : ℝ) :=
  ∃ E : W → V → ℝ, (∀ i y, 0 ≤ E i y) ∧ n * avg σ ν E ≤ K*e^2 ∧
    ∀ i, 0 < σ.mass i → ∀ y, 0 < g y → |X i y| ≤ e^3 ∨ X i y ^ 2 ≤ E i y

theorem Approx.gap (ha : Approx σ ν u q X n e C K) (hx : Exceptions σ ν g X n e K)
    (he : e ∈ Set.Ioc (0:ℝ) 1) (hk : 0 ≤ K)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    (hp : Weighted.Input μ ν L n r p δ c) :
    score σ ν L f g (signal e u q) - score σ ν L f g X ≤ (2/c)*(5*K*e^2) := by
  obtain ⟨E,hen,he',hu⟩ := hx
  have hc := hp.tests.param
  have hn := hp.power
  have ht (i y) : 0 ≤ slack e X (proj u q) E i y := by
    have := hen i y
    unfold slack
    positivity
  apply (score_gap hf hg hp.size (by positivity) ht (fun i hi y hy =>
    approximate he.1 (hen i y) (hu i hi y hy))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (slack_sum he hk ha.energy ha.tail he') (by positivity)


end Bulk

end Subthree
