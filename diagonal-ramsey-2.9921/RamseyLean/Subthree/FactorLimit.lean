import Subthree.AdjacentFactors

/-! Combine pointwise approximations on the two sides of zero. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

namespace Approx
variable {a b c : ℝ} {A B : ℝ → ℂ}

lemma one (h : a ≤ b) : Approx a b (fun _ => 1) :=
  ⟨fun _ _ => 1,fun _ => Factors.one h,fun _ => tendsto_const_nhds⟩

lemma append (h : Approx a b A) (k : Approx b c B) :
    Approx a c (fun u => A u * B u) := by
  obtain ⟨F,hf,he⟩ := h
  obtain ⟨G,hg,hd⟩ := k
  exact ⟨fun n u => F n u * G n u,fun n => (hf n).append (hg n),fun u => (he u).mul (hd u)⟩

lemma mul (h : Approx a b A) (k : Poles B) :
    Approx a b (fun u => A u * B u) := by
  obtain ⟨F,hf,he⟩ := h
  exact ⟨fun n u => F n u * B u,fun n => (hf n).mul k,fun u => (he u).mul_const _⟩

theorem good (h : Approx 0 2 A) (k : Approx 0 2 B) {s D : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D) :
    Good (fun u => baseFn s D u * (A u * B (-u))) := by
  obtain ⟨F,hf,he⟩ := h
  obtain ⟨G,hg,hk⟩ := k
  apply good_base_limit (G := fun n u => F n u * G n (-u)) hs hd
    (fun n => (hf n).good (hg n) hs hd) _ (fun u => (he u).mul (hk (-u)))
  intro n u
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hg n).bound (-u))).trans ((hf n).bound u)

end Approx

end Inverse

end Subthree.Marginal.Extreme
