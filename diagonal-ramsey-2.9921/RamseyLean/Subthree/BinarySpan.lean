import Subthree.MeshProduct

/-! Fractional generators have the same closed product span as
indicator generators. Use orthogonality to pass to the weak limit. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)}

def indicators (μ : ∀ i, Weights (W i)) (J : ℕ → Type) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (n : ℕ → ℕ) : Set (Space (Mats W W)) :=
  {x | ∃ (s : Sets J) (R S : Lists W (Common s) n), R.μ = μ ∧ S.μ = μ ∧
    R.Binary ∧ S.Binary ∧ project n (image (R.counts S)) = x}

lemma average_span {s : Sets J} {R S : Lists W (Common s) n}
    (hr : R.μ = μ) (hs : S.μ = μ) (m : ℕ) :
    project n (image ((R.average m).counts (S.average m))) ∈
      Submodule.span ℝ (indicators μ J n) := by
  rw [Lists.average_projection]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  exact Submodule.subset_span ⟨s,R.threshold m a,S.threshold m b,hr,hs,
    R.binary m a,S.binary m b,rfl⟩

theorem fraction_span {s : Sets J} {R S : Lists W (Common s) n}
    (hr : R.μ = μ) (hs : S.μ = μ) :
    project n (image (R.counts S)) ∈ (Submodule.span ℝ (indicators μ J n)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro w hw
  apply tendsto_nhds_unique (R.average_weak S w)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun m =>
    ((Submodule.mem_orthogonal _ _).mp hw _ (average_span hr hs m)).symm)

theorem indicator_upper :
    Generator.generated (family μ J n) ≤
      (Submodule.span ℝ (indicators μ J n)).topologicalClosure := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨A,ha,B,hb,rfl⟩
  obtain ⟨s,R,S,hr,hs,he⟩ := original ha hb
  rw [he]
  exact fraction_span hr hs

end Padded
end Subthree.Frob
