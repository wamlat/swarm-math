import Subthree.SlotMajorant

/-! Compare all even moments of a mixed tensor row to higher
moments of its individual vector slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))
variable (X : ∀ i, W i → A → Vec (I i))

variable [Nonempty A]

def component (a : A) (i : ℕ) (w : W i) : Vec (I i) := X i w a

lemma mixed_moment (m : A → ℝ) (hm : ∀ a, 0 < m a) (s i : ℕ) :
    gramMoment (μ i) (tensors X i) (2*s) ≤ (∏ a, m a) *
      ∑ a, gramMoment (μ i) (component X a i) (2*(s*Fintype.card A)) /
        m a ^ Fintype.card A := by
  unfold gramMoment
  rw [← avg_sum_div,← Weights.avg_scale]
  apply (μ i).avg_mono
  intro j k
  simp only [kernel,tensors,word_inner,component]
  exact scaled_product _ m hm s

variable {μ X}

lemma mixed_bounded (h : ∀ a, HasMoments μ (component X a)) :
    HasMoments μ (tensors X) := by
  intro s
  have ht := tendsto_finsetSum univ fun a _ => (h a (s * Fintype.card A)).converges
  apply (of_limit ht).mono
  filter_upwards with i
  rw [← power_square, abs_of_nonneg (sq_nonneg _),power_square]
  simpa using mixed_moment μ X (fun _ => 1) (fun _ => one_pos) s i

lemma mixed_limit (h : ∀ a, HasMoments μ (component X a))
    (m : A → ℝ) (hm : ∀ a, 0 < m a) (s : ℕ) :
    limit (fun i => gramMoment (μ i) (tensors X i) (2*s)) ≤
    (∏ a, m a) * ∑ a, limit (fun i =>
      gramMoment (μ i) (component X a i) (2*(s*Fintype.card A))) / m a ^ Fintype.card A :=
  le_of_tendsto_of_tendsto' (mixed_bounded h s).converges
    ((tendsto_finsetSum univ fun a _ =>
      (h a (s*Fintype.card A)).converges.div_const (m a ^ Fintype.card A)).const_mul _)
    (mixed_moment μ X m hm s)

end Tensor
end Subthree.Frob
