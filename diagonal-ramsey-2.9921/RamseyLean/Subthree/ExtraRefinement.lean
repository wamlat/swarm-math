import Subthree.ProjectedCounts

/-! A further partition only needs a size bound. Compare it with
an accurate refinement to obtain the mixed estimate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe

variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

open Mixed
variable [DecidableEq W] [DecidableEq V] {r z z' : W → W} {s w w' : V → V}

lemma finer_square (μ : Weights W) (hz : Refines z' z) (u : W → ℝ) :
    μ.mean (fun i => (Observe.project μ z u i)^2) ≤
      μ.mean (fun i => (Observe.project μ z' u i)^2) := by
  let a := Observe.project μ z u
  let b := Observe.project μ z' u
  have he : μ.mean (fun i => a i * b i) = μ.mean (fun i => (a i)^2) := by
    have ht := project_test μ hz u u
    rw [← (project_known μ z u).test μ u] at ht
    simpa only [a,b,pow_two] using ht
  have h : μ.mean (fun i => 2*(a i * b i)) ≤
      μ.mean (fun i => (a i)^2 + (b i)^2) :=
    μ.mean_mono fun i => by nlinarith only [sq_nonneg (a i - b i)]
  rw [Weights.mean_scale,Weights.mean_add,he] at h
  exact le_of_add_le_add_left (by rw [← two_mul]; exact h)

omit [DecidableEq V] in
lemma finer_energy (μ : Weights W) (ν : Weights V) (hz : Refines z' z)
    (f : W → L → ℝ) (g : V → L → ℝ) :
    entryEnergy μ ν (estimates μ z f) g ≤ entryEnergy μ ν (estimates μ z' f) g := by
  rw [entryEnergy,entryEnergy,
    μ.mean_comm ν (fun i j => matchesAt (estimates μ z f) g i j ^ 2),
    μ.mean_comm ν (fun i j => matchesAt (estimates μ z' f) g i j ^ 2)]
  simp_rw [project_count]
  exact ν.mean_mono fun j => finer_square μ hz (fun i => matchesAt f g i j)

variable [DecidableEq L]

lemma refine_extra (hf : Family μ f n k C) (hg : Family ν g n m D)
    (hx : Accurate μ f n k C τ r z) (hy : Accurate ν g n m D τ s w)
    (ht : 0 < τ) (hz : Refines z' z) (hw : Refines w' w)
    {a b c : ℝ} (ha : size r ≤ a) (hb : size s ≤ b) (hc : size w' ≤ c) :
    ‖rows μ (estimates μ z' f) * (rows ν (estimates ν w' g))ᵀ -
      rows μ (estimates μ z f) * (rows ν (estimates ν w g))ᵀ‖^2 ≤
        2*(budget n k m C D τ a c + budget n m k D C τ b a) := by
  obtain ⟨v,hv⟩ := observation hg ht w'
  have he := finer_energy ν μ hv.finer g (residual μ z f)
  rw [swap_energy,swap_energy ν μ (estimates ν v g)] at he
  have h₁ := (increment_energy μ ν hz f _).trans
    ((he.trans (control hf hx hv)).trans (budget_mono hf hg ha hc))
  have h₂ := (increment_energy ν μ hw g _).trans
    ((control hg hy hx).trans (budget_mono hg hf hb ha))
  rw [← match_rows,← match_rows,← encode_sub,encode_norm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
  apply two_terms
  intro i j
  simp only [matchesAt,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold increment
  ring

end Subthree.Frob
