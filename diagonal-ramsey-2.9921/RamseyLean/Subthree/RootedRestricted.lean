import Subthree.RootedResolution

/-! Row restrictions may be absorbed into the second tensor in a split. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

def cut (T : Event W) (x : ∀ i, W i → Vec (I i)) (i : ℕ) (w : W i) :=
  mark T i w • x i w

lemma cut_moments (h : HasMoments μ x) (T : Event W) : HasMoments μ (cut T x) := by
  intro s
  apply (h s).mono
  filter_upwards with i
  have hn (v : W i → Vec (I i)) : 0 ≤ gramMoment (μ i) v (2*s) := by
    rw [gramMoment,Weights.avg_rows]
    exact (μ i).mean_nonneg fun _ => (μ i).mean_nonneg fun _ => by
      rw [mul_comm,pow_mul]
      exact sq_nonneg _
  rw [abs_of_nonneg (hn _),gramMoment,gramMoment]
  apply (μ i).avg_mono
  intro u v
  rw [kernel,kernel,cut,cut,real_inner_smul_left,real_inner_smul_right]
  rw [mul_pow,mul_pow]
  rw [← mul_assoc]
  apply mul_le_of_le_one_left
  · rw [mul_comm,pow_mul]
    exact sq_nonneg _
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (mark_nn _ _ _) (mark_nn _ _ _))
    ((mul_le_of_le_one_left (mark_nn _ _ _) (mark_le _ _ _)).trans (mark_le _ _ _))

end Subthree.Frob.Tensor.Rooted
