import Subthree.BatchScale

/-! A single fourth-moment estimate for every subset within the trace budget. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable {p : L → Matrix I I ℝ} {T₀ : Matrix I K ℝ}

omit [Fintype L] in
lemma batch_test (hp : Blocks p (d^2)) (hn : 0 < n) (hd : 0 < d)
    (ho : Op T₀ (√(1/d))) (hk : t.card ≤ ⌈n/d^2⌉₊) :
    Op ((∑ i ∈ t, p i)*T₀) (√(scale n d)) ∧
      ‖(∑ i ∈ t, p i)*T₀‖^2 ≤ scale n d*n := by
  have he := hp.sum t
  constructor
  · exact Op.weaken (Op.trans he.bound zero_le_one ho)
      (by rw [one_mul]; exact Real.sqrt_le_sqrt (scale_le hn hd))
  apply (pow_le_pow_left₀ (norm_nonneg _) (Op.right ho (by positivity) _) 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity),sq_trace he]
  exact (mul_le_mul_of_nonneg_left (hp.total t) (by positivity)).trans (batch_rank hn hd hk)

omit [Fintype L] in
lemma batch_fourth (hp : Blocks p (d^2)) (hn : 0 < n) (hd : 0 < d)
    (ho : Op T₀ (√(1/d))) (hz : Fourth μ z n C) (hk : t.card ≤ ⌈n/d^2⌉₊) :
    ∑ j ∈ t, μ.mean (fun i => ‖p j*(T₀*z i)‖^4) ≤ C*scale n d^2 := by
  obtain ⟨hu,hv⟩ := batch_test hp hn hd ho hk
  apply le_trans _ (hz _ (scale_pos hn hd) hu hv)
  rw [show ∑ j ∈ t, μ.mean (fun i => ‖p j*(T₀*z i)‖^4) =
      μ.mean (fun i => ∑ j ∈ t, ‖p j*(T₀*z i)‖^4) by
    simp only [Weights.mean, mul_sum]; exact sum_comm]
  apply μ.mean_mono
  intro i
  rw [Matrix.mul_assoc]
  simp only [show 4 = 2*2 by rfl,pow_mul,← hp.energy]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

lemma blocks_fourth (hp : Blocks p (d^2)) (hn : 0 < n) (hd : 0 < d)
    (ho : Op T₀ (√(1/d))) (hz : Fourth μ z n C) (hC : 0 ≤ C) :
    ∑ j, μ.mean (fun i => ‖p j*(T₀*z i)‖^4) ≤
      C*(scale n d^2 + 2*scale n d*((Fintype.card L:ℝ)*d/n)) := by
  have hl := subset_budget univ (Nat.ceil_pos.mpr (by positivity : 0 < n/d^2))
    (by positivity : 0 ≤ C*scale n d^2)
    (fun j => μ.mean (fun i => ‖p j*(T₀*z i)‖^4))
    (fun _ _ => batch_fourth hp hn hd ho hz)
  rw [card_univ] at hl
  exact hl.trans (batch_cost hn hd (Nat.cast_nonneg _) hC)


end Middle

end Localize

end Residual

end Subthree.Frob
