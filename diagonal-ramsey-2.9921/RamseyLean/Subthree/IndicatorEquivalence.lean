import Subthree.BinarySpan

/-! The limiting and finite versions of the correspondence
between padded products and match counts. -/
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

def inclusion (s : Sets J) (i : ℕ) : Common s i ↪ J i :=
  Function.Embedding.subtype _

lemma lift_list {s : Sets J} (R : Lists W (Common s) n) (hr : R.μ = μ) :
    ∃ A ∈ family μ J n, ∀ i, A.T i = R.matrix i * slot (inclusion s i) := by
  subst μ
  have h : ∀ᶠ i in U,
      Form (R.μ i) (R.matrix i * slot (inclusion s i)) (n i) R.k R.C :=
    R.valid.mono fun i hi => ⟨Common s i,inferInstance,inclusion s i,R.f i,hi,rfl⟩
  obtain ⟨A,ha,hA⟩ := realize h
  exact ⟨A,ha,congrFun hA⟩

lemma count_factor {s : Sets J} {R S : Lists W (Common s) n}
    (hr : R.μ = μ) (hs : S.μ = μ) :
    project n (image (R.counts S)) ∈ Generator.factors (family μ J n) := by
  obtain ⟨A,ha,hA⟩ := lift_list R hr
  obtain ⟨B,hb,hB⟩ := lift_list S hs
  refine ⟨A,ha,B,hb,?_⟩
  apply congrArg (project n)
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change A.T i * (B.T i)ᵀ = R.matrix i * (S.matrix i)ᵀ
  rw [hA,hB,kernel]

theorem indicator_equivalence :
    Generator.generated (family μ J n) =
      (Submodule.span ℝ (indicators μ J n)).topologicalClosure := by
  refine le_antisymm indicator_upper ?_
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨s,R,S,hr,hs,_,_,rfl⟩
  exact count_factor hr hs

end Padded
end Subthree.Frob
