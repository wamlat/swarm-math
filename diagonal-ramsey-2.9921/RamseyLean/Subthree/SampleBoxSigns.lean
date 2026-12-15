import Subthree.SampleSigns

/-! One pair of sign functions detects a large four-cycle average. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}

lemma above_mean (ν : Weights V) (f : V → ℝ) : ∃ z, ν.mean f ≤ f z := by
  have h : (univ : Finset V).Nonempty := by
    by_contra hn
    have ht := ν.total
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨z,_,hz⟩ := exists_max_image _ f h
  exact ⟨z,ν.mean_le fun x => hz x (mem_univ x)⟩

omit [Fintype V] in
lemma auto_bound (μ : Weights W) (hT : ∀ x y, |T x y| ≤ M) (z y : V) :
    |auto μ T y z| ≤ M^2 := by
  apply (absolute _ _).trans
  apply Weights.mean_le
  intro x
  rw [abs_mul,sq]
  exact mul_le_mul (hT x y) (hT x z) (abs_nonneg _) ((abs_nonneg _).trans (hT x y))

lemma box_signs (μ : Weights W) (ν : Weights V) (hM : 0 ≤ M) (hT : ∀ x y, |T x y| ≤ M) :
    ∃ (p : W → Bool) (q : V → Bool),
      box μ ν T ≤ M^3 * corr μ ν T (spin ∘ p) (spin ∘ q) := by
  obtain ⟨z,hz⟩ := above_mean ν (fun z => ν.mean fun y => auto μ T y z ^ 2)
  have he : ν.mean (fun y => auto μ T y z ^ 2) =
      corr μ ν T (fun x => T x z) (fun y => auto μ T y z) := by
    rw [corr_flip]
    apply congrArg ν.mean
    funext y
    simp only [mul_assoc,Weights.mean_scale,mul_comm (T _ z) (T _ y),sq,auto]
  obtain ⟨p,hp⟩ := corr_max μ ν T (fun x => hT x z) (fun y => auto μ T y z)
  rw [corr_flip μ ν T (spin ∘ p)] at hp
  obtain ⟨q,hq⟩ := corr_max ν μ (fun y x => T x y) (auto_bound μ hT z) (spin ∘ p)
  rw [corr_flip ν μ _ (spin ∘ q)] at hq
  refine ⟨p,q,?_⟩
  rw [box,Weights.avg_columns,show M^3 = M * M^2 by ring,mul_assoc]
  exact hz.trans (he.le.trans (hp.trans (mul_le_mul_of_nonneg_left hq hM)))

end Subthree.Labels.Samples
