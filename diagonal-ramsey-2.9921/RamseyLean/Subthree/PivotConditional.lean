import Subthree.PivotBad

/-! Averaging on a cell at fixed pivots. Only the first term of the estimate uses entropy. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def weight (ν : Weights V) (L : W → V → ℝ) (r c t : ℝ) (x : Fin k → W) (i : W) :=
  exp ((c/4) * linear ν L r t x i)

theorem conditional (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4)
    (d : Density σ μ D) {H : ℝ} (hH : 0 < H) (x : Fin k → W) :
    σ.mean (weight ν L r c t x) ≤
      exp D * (price u δ c * base u δ ^ k) +
      energy σ (weight ν L r c t x) * H⁻¹ +
      H * ((ν.mean (tilt L r t x)-1)^2 + energy σ (gap ν L r t x)) := by
  have hn (y) : 0 ≤ tilt L r t x y :=
    (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k).trans (tilt_bounds h ht x y).1
  obtain ⟨ρ,hd⟩ := densityLaw ν hn
  have he (i : W) : ν.mean (tilt L r t x) * ρ.mean (L i) - linear ν L r t x i =
      gap ν L r t x i := by
    rw [← hd.test,gap,action]
    simp only [mul_comm (L i _)]
  have hz (i : W) := bad h.tests.param (z := ρ.mean (L i))
    (y := linear ν L r t x i) (ν.mean_nonneg hn) hH
  simp_rw [he,div_eq_mul_inv _ H] at hz
  apply (σ.mean_mono hz).trans
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_right,
    Weights.mean_scale σ H,Weights.mean_add,Weights.mean_const]
  exact add_le_add_left (add_le_add_left
    ((transfer d (fun i => by positivity)).trans
      (mul_le_mul_of_nonneg_left (pay h ht hd) (exp_pos _).le)) _) _

end Pivot
end Subthree.Weighted

