import Subthree.LabelSublist

/-! Two padded lists share just their common occupied slots.
Removing every other coordinate preserves their product exactly. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq J]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma lift_index (u : I ↪ J) (S : Finset J) (h : ∀ j ∈ S, j ∈ Set.range u) :
    ∃ v : ↥S ↪ I, ∀ j : S, u (v j) = j := by
  choose a ha using fun j : S => h j j.property
  have hinj : Function.Injective a := by
    intro i j he
    apply Subtype.ext
    exact (ha i).symm.trans ((congrArg u he).trans (ha j))
  exact ⟨⟨a,hinj⟩,ha⟩

lemma Form.align {A : Matrix W J ℝ} {B : Matrix V J ℝ} {ν : Weights V}
    (ha : Form μ A n k C) (hb : Form ν B n m D) :
    ∃ (s : Finset J) (f : W → ↥s → ℝ) (g : V → ↥s → ℝ),
      Family μ f n k C ∧ Family ν g n m D ∧ A*Bᵀ = rows μ f * (rows ν g)ᵀ := by
  classical
  obtain ⟨I,_,u,f,hf,rfl⟩ := ha
  obtain ⟨K,_,v,g,hg,rfl⟩ := hb
  let s := univ.filter fun j => j ∈ Set.range u ∧ j ∈ Set.range v
  obtain ⟨p,hp⟩ := lift_index u s fun _ h => (mem_filter.mp h).2.1
  obtain ⟨q,hq⟩ := lift_index v s fun _ h => (mem_filter.mp h).2.2
  let e : ↥s ↪ J := Function.Embedding.subtype _
  refine ⟨s,_,_,sublist hf p,sublist hg q,pair_restrict _ _ e ?_ ?_ ?_⟩
  · intro w j
    rw [show e j = u (p j) from (hp j).symm,read]
    rfl
  · intro w j
    rw [show e j = v (q j) from (hq j).symm,read]
    rfl
  intro w z j hj
  by_cases h : j ∈ Set.range u
  · have hx : ∀ l, v l ≠ j := fun l hl =>
      hj ⟨j,mem_filter.mpr ⟨mem_univ j,h,l,hl⟩⟩ rfl
    rw [outside v _ z hx,mul_zero]
  rw [outside u _ w (fun l hl => h ⟨l,hl⟩),zero_mul]

end Padded
end Subthree.Frob
