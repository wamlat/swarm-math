import Subthree.UniformListTrace

/-! The list family on n cubed slots satisfies the common
projection hypotheses of Section 7. -/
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

theorem trace_condition (hn : Tendsto n U atTop) {A : Generator W J n}
    (h : A ∈ family μ J n) : Support.TraceCondition A (algebra J) := by
  obtain ⟨k,C,hk⟩ := h
  obtain ⟨I,_,u,f,hf,_⟩ := hk.exists.choose_spec
  intro ε he
  obtain ⟨d,H,hh,ht⟩ := uniform_trace k C hf.constant he
  have hs := (hk.and (hn.eventually ht)).mono (fun i hi => hi.2 hi.1)
  obtain ⟨X,hX⟩ := witnesses hs
  exact ⟨X,⟨d,H,hh,hX.mono fun _ hi => hi.1⟩,hX.mono fun _ hi => hi.2⟩

theorem admissible (hn : Tendsto n U atTop) (hr : Room J n) :
    Generator.Admissible (family μ J n) where
  packed := packed hn hr
  support := fun _ h => supported hn h
  algebra := fun _ h => ⟨algebra J,trace_condition hn h,insertions h⟩

theorem cubic_admissible (hn : Tendsto n U atTop) :
    Generator.Admissible (family μ (Slots n) n) := admissible hn (cubic hn)

end Padded
end Subthree.Frob
