import Subthree.BulkEnergyTop

/-! One projection simultaneously controls the average radius, energy, and error in the cosine test. -/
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

theorem compress {N : ℕ} (hn : 0 < N) (hb : 0 ≤ b) (hd : 0 < D) (hc : C^2 ≤ D)
    (hu : ∀ i, ‖u i‖ ≤ C) (hq : ∀ y, ‖q y‖ ≤ C)
    (ho : Op (analysis σ u) (√(D/√(N:ℝ))))
    (ht : Top (analysis ν q)ᵀ N (b/√(N:ℝ))) (hk : b + D*b ≤ K) :
    ∃ z : V → Vec I, Approx σ ν u z (proj u q) N (eps N) C K := by
  classical
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hD : ‖analysis σ u‖^2 ≤ D := by
    rw [analysis_norm]
    exact (σ.mean_le fun i => pow_le_pow_left₀ (norm_nonneg _) (hu i) 2).trans hc
  obtain ⟨P,hP,h1,h2⟩ := cut_top ht (by positivity) hd hD
  have hk' := (le_add_of_nonneg_left hb).trans hk
  refine ⟨fun y => P*q y,hu,fun y =>
    ((hP.bound _).trans_eq (one_mul _)).trans (hq y),?_,?_,?_⟩
  · rw [proj_norm]
    exact (h1.trans (div_sqrt_le hn hb (by decide : 2 ≤ 50))).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hk)
        (sq_nonneg _))
  · rw [proj_energy]
    exact (energy_top ht hn' hd hD ho).trans hk'
  rw [proj_tail]
  rw [← mul_div_assoc] at h2
  exact (h2.trans (div_sqrt_le hn (by positivity) (by decide : 4 ≤ 50))).trans
    (mul_le_mul_of_nonneg_right hk' (by positivity))


end Bulk

end Subthree
