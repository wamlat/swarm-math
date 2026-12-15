import Subthree.FlatAbsolute

/-! One diagonal selection of projections with a vanishing error in trace and directional probabilities. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Flat
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

structure Subspaces (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ) where
  proj : ∀ i, Matrix (I i) (I i) ℝ
  level : ℕ → ℝ
  pos : ∀ i, 0 < level i
  small : Tendsto level U (𝓝 0)
  good : ∀ᶠ i in U, Good (μ i) (x i) (n i) (level i) (level i) (proj i)

lemma select_spaces (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∃ P, Good (μ i) (x i) (n i) ε ε P) :
    Nonempty (Subspaces μ x n) := by
  classical
  obtain ⟨k,hk,_,hp⟩ := Ultra.select (fun m i =>
    ∃ P, Good (μ i) (x i) (n i) (Ultra.allowance m) (Ultra.allowance m) P)
    (fun m => h _ (Ultra.allowance_pos m))
  let f i := Ultra.allowance (k i)
  let ok (i : ℕ) := Good (μ i) (x i) (n i) (f i) (f i)
  let P := fun i => if h : ∃ A, ok i A then Classical.choose h else 0
  refine ⟨P,f,fun i => Ultra.allowance_pos _,Ultra.allowance_limit.comp hk,?_⟩
  filter_upwards [hp] with i hi
  change ok i (P i)
  have hu : ∃ A, ok i A := hi
  simp only [P,dite_eq_left hu]
  exact Classical.choose_spec hu

namespace Subspaces
variable (S : Subspaces μ x n)

theorem flat {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ v : Vec (I i), ‖v‖ = 1 → S.proj i * v = v →
      (n i:ℝ)*(μ i).mean (exceed (x i) t v) < ε := by
  filter_upwards [S.good,S.small.eventually (ge_mem_nhds ht),
    S.small.eventually (ge_mem_nhds (show 0 < ε/2 by positivity))] with i hi hu hl
  intro v hv hf
  exact (hi.absolute (Nat.cast_nonneg _) hu hv hf).trans_le (by linarith only [hl])

theorem loss {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in U, IsProj (S.proj i) ∧
      ((1 : Matrix (I i) (I i) ℝ) - S.proj i).trace ≤ δ*(n i:ℝ)^2 := by
  filter_upwards [S.good,S.small.eventually (ge_mem_nhds hd)] with i hi hu
  exact ⟨hi.projection,hi.loss.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))⟩

end Subspaces

end Flat

end Residual

end Subthree.Frob
