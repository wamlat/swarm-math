import Subthree.DiscardedCost

/-! For a singleton, the lower cutoff saves dimension while discarding little Gram mass. Other blocks may keep the identity. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq I]

def lost (Q : Matrix I I ℝ) (x : W → Vec I) (i : W) := Q*x i-x i

omit [DecidableEq I] in
structure Lower (μ : Weights W) (x : W → Vec I) (Q : Matrix I I ℝ) (L₀ a : ℝ) : Prop where
  proj : IsProj Q
  loss : L₀^6 * gramMoment μ (lost Q x) 2 ≤ a

omit [Fintype W] in
lemma lost_eq (Q : Matrix I I ℝ) (x : W → Vec I) :
    lost Q x = fun i => -((1-Q)*x i) := by
  funext i
  rw [lost,Matrix.sub_mul,Matrix.one_mul,neg_sub]

lemma Lower.envelope (h : Lower μ x Q L₀ a) (hx : Envelope μ x G) :
    Envelope μ (lost Q x) G := by
  rw [lost_eq]
  exact (hx.map h.proj.compl.bound).neg

lemma lower_id (μ : Weights W) (x : W → Vec I) (L₀ : ℝ) (ha : 0 ≤ a) :
    Lower μ x 1 L₀ a := by
  refine ⟨⟨Matrix.transpose_one,Matrix.one_mul _⟩,?_⟩
  simpa [lost,gramMoment,kernel,Weights.avg_const] using ha

theorem lower_exists (hn : 0 < N) (hl : 0 < L₀) (hx : energy μ x ≤ a*N) :
    ∃ Q : Matrix I I ℝ, Lower μ x Q L₀ a ∧ Coordinates Q ∧ Q.trace ≤ a*N^2*L₀^6 := by
  have ht : 0 < 1/(N*L₀^6) := by positivity
  obtain ⟨Q,hq⟩ := cut_exists μ x ht
  refine ⟨Q,⟨hq.proj,?_⟩,hq.coords,?_⟩
  · have hm := gram_variance hq.low
    have he := (contracted_energy hq.proj.compl.bound μ x).trans hx
    have hh := hm.trans (mul_le_mul_of_nonneg_left he ht.le)
    rw [lost_eq]
    simp only [gramMoment,kernel,inner_neg_left,inner_neg_right,neg_neg]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L₀^6)).trans_eq (by field_simp)
  · apply le_of_mul_le_mul_left _ ht
    exact (hq.count.trans hx).trans_eq (by field_simp)

end Slots

end Subthree.Frob
