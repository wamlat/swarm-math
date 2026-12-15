import Subthree.GramTraceError

/-! Approximation of the coefficient Gram matrix to any prescribed
accuracy in normalized trace norm. Both bounds are uniform in the
ambient dimensions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded


theorem uniform_trace (k : ℕ) (C : ℝ) (hc : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : ℕ) (H : ℝ), 0 ≤ H ∧
      ∀ᶠ n : ℕ in atTop, ∀ {W J : Type} [Fintype W] [Fintype J] [DecidableEq J]
        {μ : Weights W} {A : Matrix W J ℝ}, Form μ A n k C →
        ∃ X : Matrix J J ℝ, Ticket X d H ∧
          nuclear ((n:ℝ) • (Aᵀ*A) - X) ≤ ε*(n:ℝ)^2 := by
  let η := (ε/2)/(√(k:ℝ)+1)
  have hp : 0 < η := by unfold η; positivity
  have hk : η * √(k:ℝ) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : √(k:ℝ)+1 ≠ 0))
  have hzero := Rates.Slow.constant 0
  obtain ⟨δ,hd,hu,h⟩ := Mixed.fixed_accuracy k C hzero (pow_pos hp 2)
  let H := Labels.height C C * Labels.ell δ
  have hh : 0 < H :=
    mul_pos (rates hc hc).2.2.2.2 (zero_lt_one.trans_le (one_ell hd hu))
  obtain ⟨d,hD⟩ := exists_nat_gt (H/δ)
  have hl := (Rates.length_limit k C hzero).div_nat.zero
  refine ⟨d,H,hh.le,?_⟩
  filter_upwards [h,hl.eventually (ge_mem_nhds (half_pos he))] with n hs hl'
  intro W J fw fj dj μ A hA
  obtain ⟨I,fi,u,f,hf,rfl⟩ := hA
  classical
  obtain ⟨z,hz⟩ := observation hf (Rates.penalty_pos _) (singleCell W)
  obtain ⟨R,hR,hr⟩ := hs hf hz (single_size W).le
  refine ⟨_,ticket u hR hd hh.le hD.le,?_⟩
  rw [extend_gram]
  apply (extend_nuclear _ _).trans
  apply gram_error hf hp.le hk hr
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  exact (predicted_norm hf hz (single_size W).le).trans ((div_le_iff₀ hn).mp hl')

end Padded
end Subthree.Frob
