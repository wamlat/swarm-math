import Subthree.LossDual

/-! Choose a maximizing column at each position and use the uniform signed bound once after normalization. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma FactorBound.scaled (h : FactorBound μ f g K d) (hc : 0 < C)
    (hu : ∀ i l, |u i l| ≤ f i l * C) (hv : ∀ i l, |v i l| ≤ g i l * C) :
    ∑ l, |perLabel μ u v K l| ≤ d * C^2 := by
  let x := fun i l => u i l / C
  let y := fun i l => v i l / C
  have ht := h.by_label (u := x) (v := y)
    (fun i l => by unfold x; rw [abs_div,abs_of_pos hc]; exact (div_le_iff₀ hc).mpr (hu i l))
    (fun i l => by unfold y; rw [abs_div,abs_of_pos hc]; exact (div_le_iff₀ hc).mpr (hv i l))
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  rw [sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun l _ => ?_
  conv => rhs; rhs; rw [← abs_of_nonneg (sq_nonneg C)]
  rw [← abs_mul,perLabel,perLabel,← Weights.mean_right]
  congr 2
  funext w
  unfold x y
  field_simp

omit [Fintype V] in
lemma FactorBound.column (h : FactorBound μ f g K d) (hc : 0 < C)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (hl : ∀ i y, |L i y| ≤ C)
    (a : I → V) :
    ∑ l, |perLabel μ (fun i l => f i l * L i (a l)) (fun i l => g i l * L i (a l)) K l|
      ≤ d * C^2 := by
  apply h.scaled hc
  · intro i l
    rw [abs_mul,abs_of_nonneg (hf i l)]
    exact mul_le_mul_of_nonneg_left (hl i _) (hf i l)
  intro i l
  rw [abs_mul,abs_of_nonneg (hg i l)]
  exact mul_le_mul_of_nonneg_left (hl i _) (hg i l)

end Subthree.Labels
