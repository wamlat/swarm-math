import Subthree.QuadraticAddition

/-! Stability for sequences under row multipliers, addition and
uniformly bounded linear maps with a controlled output support. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

lemma Family.mask (h : Family μ n x) (g : ∀ i, W i → ℝ) (hg : ∀ i w, |g i w| ≤ 1) :
    Family μ n (fun i w => g i w • x i w) := by
  obtain ⟨k,C,hk⟩ := h
  exact ⟨k,C,hk.mono fun i hi => hi.mask (g i) (hg i)⟩

lemma Family.add (hx : Family μ n x) (hy : Family μ n y) :
    Family μ n (fun i w => x i w + y i w) := by
  obtain ⟨k,C,hk⟩ := hx
  obtain ⟨m,D,hm⟩ := hy
  exact ⟨k+m,4*(C+D),(hk.and hm).mono fun _ hi => hi.1.add hi.2⟩

lemma Family.transform (hx : Family μ n x) (M : ∀ i, Mats J I i)
    {D : ℝ} (hd : 0 ≤ D) (ho : ∀ᶠ i in U, Op (M i) D)
    {m : ℕ} (hs : ∀ᶠ i in U, Occupies (fun w => M i * x i w) (n i) m) :
    Family μ n (fun i w => M i * x i w) := by
  obtain ⟨k,C,hk⟩ := hx
  refine ⟨m,C*(1+D^2),?_⟩
  filter_upwards [hk,ho,hs] with i hi hu hv
  exact hi.transform (M i) hd hu hv

lemma Family.zeros (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)]
    (hn : Tendsto n U atTop) : Family μ n (fun i _ => (0 : Vec (I i))) := by
  refine ⟨0,1,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  refine ⟨hi,le_rfl,⟨∅,by simp,by simp⟩,by simp,?_⟩
  intro v s
  by_cases hs : s = 0
  · simp [hs,Weights.mean_const]
  simp only [inner_zero_left,zero_pow (by omega : 2*s ≠ 0),Weights.mean_const]
  positivity

end Quad
end Subthree.Frob
