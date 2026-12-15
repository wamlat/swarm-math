import Subthree.StackedCut

/-! Remove the newly sampled block by variance, leaving the corresponding interaction on fewer slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

lemma load_rotation (hb : B ∈ cuts S) (hc : C ∈ cuts (S \ B))
    (Z : Matrix J (A → I) ℝ) (l : Fin n → W)
    (hv : Residual.Variance μ (oneRow t C) b) :
    energy μ (fun w => loadRow μ t Z (cut_sub hb)*interaction t (S \ B) C l w) ≤
      b * energy μ (fun w => slice Z (S \ C) * interaction t (S \ C) B l w) := by
  simp only [energy,load_norm,interaction]
  rw [Weights.mean_comm,← Weights.mean_scale]
  apply μ.mean_mono
  intro w
  simp only [rows,rotate (cut_sub hb) (cut_sub hc) (oneRow t B w)
    _ (expand (total t l))]
  exact variance_weave ((cut_sub hc).trans sdiff_subset) Z _ hv

lemma load_split (hb : B ∈ cuts S) (hc : C ∈ cuts (S \ B))
    (Z : Matrix J (A → I) ℝ) (n : ℕ)
    (hv : Residual.Variance μ (oneRow t C) b) :
    splitCost μ t (S \ B) C (loadRow μ t Z (cut_sub hb)) n ≤
      b * splitCost μ t (S \ C) B (slice Z (S \ C)) n := by
  rw [splitCost,splitCost,← Weights.mean_scale]
  exact (draws n μ).mean_mono fun l => load_rotation hb hc Z l hv

end Slots

end Subthree.Frob
