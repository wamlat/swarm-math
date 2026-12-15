import Subthree.CellLaw

/-! Self-adjointness, the tower property, and conditioning finite
transition probabilities. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

def project (μ : Weights W) (z : W → W) (f : W → ℝ) (i : W) :=
  (law μ z i).mean f

lemma project_known (μ : Weights W) (z : W → W) (f : W → ℝ) :
    Known z (project μ z f) := by
  intro i j h
  rw [project,project,law_known μ z i j h]

lemma Known.fixed (hf : Known z f) (μ : Weights W) : project μ z f = f := by
  funext i
  apply Eq.trans _ ((law μ z i).mean_const (f i))
  exact eq_mean _ fun j hj => hf j i (supported μ z i j hj)

lemma Known.pull (hf : Known z f) (μ : Weights W) (g : W → ℝ) (i : W) :
    project μ z (fun j => f j*g j) i = f i * project μ z g i := by
  rw [project,project,← Weights.mean_scale]
  apply eq_mean
  intro j hj
  rw [hf j i (supported μ z i j hj)]

lemma duality (μ : Weights W) (z : W → W) (f g : W → ℝ) :
    μ.mean (fun i => f i * project μ z g i) = μ.mean (fun i => g i * project μ z f i) := by
  simp only [project,Weights.mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  calc
    _ = μ.mass i * (law μ z i).mass j * (f i*g j) := by ring
    _ = _ := by rw [balance]; ring

lemma Known.test (hf : Known z f) (μ : Weights W) (g : W → ℝ) :
    μ.mean (fun i => f i * project μ z g i) = μ.mean (fun i => f i * g i) := by
  rw [duality,hf.fixed]
  simp only [mul_comm (g _) (f _)]

theorem preserve (μ : Weights W) (z : W → W) (f : W → ℝ) :
    μ.mean (project μ z f) = μ.mean f := by
  have he : Known z (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  simpa only [one_mul] using he.test μ f

lemma project_test (μ : Weights W) {w z : W → W} (hw : Refines w z) (f g : W → ℝ) :
    μ.mean (fun i => project μ z f i * project μ w g i) =
      μ.mean (fun i => project μ z f i * g i) :=
  ((project_known μ z f).finer hw).test _ _

def mix (μ : Weights W) (p : W → Weights L) : Weights L where
  mass l := μ.mean fun i => (p i).mass l
  nonneg l := μ.mean_nonneg fun i => (p i).nonneg l
  total := by
    rw [← Labels.mean_fin μ univ (fun i l => (p i).mass l)]
    simp only [Weights.total,Weights.mean_const]

def predict (μ : Weights W) (z : W → W) (p : W → Weights L) (i : W) :=
  mix (law μ z i) p

lemma prediction (μ : Weights W) (z : W → W) (p : W → Weights L) (i : W) (l : L) :
    (predict μ z p i).mass l = project μ z (fun j => (p j).mass l) i := rfl

lemma predict_known (μ : Weights W) (z : W → W) (p : W → Weights L) :
    Known z (predict μ z p) := by
  intro i j he
  rw [predict,predict,law_known μ z i j he]

omit [DecidableEq W] in
lemma mix_ac {ρ : Weights W} (h : AC ρ μ) (p : W → Weights L) :
    AC (mix ρ p) (mix μ p) := by
  intro l hl
  by_contra! hh
  have h0 : ρ.mean (fun i => (p i).mass l) ≤ ρ.mean (fun _ => 0) := by
    apply ρ.mean_except
    intro i hi
    have hle : μ.mass i * (p i).mass l ≤ (mix μ p).mass l :=
      single_le_sum (f := fun i => μ.mass i * (p i).mass l)
        (fun i _ => mul_nonneg (μ.nonneg _) ((p i).nonneg _)) (mem_univ i)
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hle.trans hh) (h i hi)
  rw [Weights.mean_const] at h0
  exact hl.not_ge h0

theorem predict_ac (hw : Refines w z) (p : W → Weights L) {i : W} (hi : 0 < μ.mass i) :
    AC (predict μ w p i) (predict μ z p i) := mix_ac (law_ac hi hw) p

end Observe
end Subthree
