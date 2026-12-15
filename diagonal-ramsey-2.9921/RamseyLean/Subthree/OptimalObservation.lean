import Subthree.Hellinger

/-! Penalized entropy minimization over deterministic refinements.
An observation with b possible outputs costs at most τ log b. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

variable {p : W → Weights L} {τ : ℝ} {r : W → W}

def size (z : W → W) := log (cells z).card

def objective (μ : Weights W) (p : W → Weights L) (τ : ℝ) (z : W → W) :=
  risk μ p z + τ*size z

structure Optimal (μ : Weights W) (p : W → Weights L) (τ : ℝ) (r z : W → W) : Prop where
  pos : 0 < τ
  finer : Refines z r
  best : ∀ w, Refines w r → objective μ p τ z ≤ objective μ p τ w

theorem optimum (μ : Weights W) (p : W → Weights L) {τ : ℝ} (ht : 0 < τ) (r : W → W) :
    ∃ z, Optimal μ p τ r z := by
  classical
  let S := univ.filter fun z => Refines z r
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ r, fun _ _ h => h⟩
  obtain ⟨z,hz,hb⟩ := S.exists_min_image (objective μ p τ) ⟨r,hr⟩
  exact ⟨z,ht,(mem_filter.mp hz).2,fun w hw => hb w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

theorem Optimal.size_bound (ho : Optimal μ p τ r z) :
    size z ≤ size r + log (Fintype.card L)/τ := by
  have h := ho.best r (fun _ _ he => he)
  rw [objective,objective] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ ho.pos]
  linarith only [h,risk_nn μ p z,risk_le μ p r]

lemma join_log (μ : Weights W) (z : W → W) (b : W → B) :
    size (join z b) ≤ size z + log (Fintype.card B) := by
  have h : ((cells (join z b)).card:ℝ) ≤ (cells z).card * (Fintype.card B:ℝ) := by
    exact_mod_cast join_size z b
  have hl := cells_pos μ (join z b)
  have hp := cells_pos μ z
  have hb := pos_of_mul_pos_right (hl.trans_le h) hp.le
  rw [size,size,← Real.log_mul hp.ne' hb.ne']
  exact Real.log_le_log hl h

theorem Optimal.gain (ho : Optimal μ p τ r z) (b : W → B) :
    risk μ p z - risk μ p (join z b) ≤ τ*log (Fintype.card B) := by
  have h := ho.best (join z b) ((join_finer z b).trans ho.finer)
  rw [objective,objective] at h
  linarith only [h,mul_le_mul_of_nonneg_left (join_log μ z b) ho.pos.le]

theorem Optimal.stable (ho : Optimal μ p τ r z) (b : W → B) :
    μ.mean (fun i => distance (predict μ (join z b) p i) (predict μ z p i)) ≤
      √(4*(τ*log (Fintype.card B))) := by
  apply le_sqrt_of_sq_le
  exact (distance_drop μ p (join_finer z b)).trans
    (mul_le_mul_of_nonneg_left (ho.gain b) (by norm_num))

end Observe
end Subthree
