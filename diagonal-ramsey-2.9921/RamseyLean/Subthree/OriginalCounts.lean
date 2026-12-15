import Subthree.AlignLists

/-! Identify every generator product with the count of matches of
two lists on the original vertices, with the original weights. -/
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

abbrev Common (s : Sets J) (i : ℕ) := ↥(s i)

theorem original {ν : ∀ i, Weights (V i)} {A : Generator W J n} {B : Generator V J n}
    (ha : A ∈ family μ J n) (hb : B ∈ family ν J n) :
    ∃ (s : Sets J) (R : Lists W (Common s) n) (S : Lists V (Common s) n),
      R.μ = μ ∧ S.μ = ν ∧ image (A.pair B) = image (R.counts S) := by
  obtain ⟨k,C,hk⟩ := ha
  obtain ⟨m,D,hm⟩ := hb
  obtain ⟨s,hs⟩ := witnesses ((hk.and hm).mono fun _ hi => hi.1.align hi.2)
  obtain ⟨f,hf⟩ := witnesses hs
  obtain ⟨g,hg⟩ := witnesses hf
  let R : Lists W (Common s) n := ⟨μ,f,k,C,hg.mono fun _ hi => hi.1⟩
  let S : Lists V (Common s) n := ⟨ν,g,m,D,hg.mono fun _ hi => hi.2.1⟩
  refine ⟨s,R,S,rfl,rfl,?_⟩
  rw [image_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [hg] with i hi
  exact (dist_eq_zero.mpr hi.2.2).symm

end Padded
end Subthree.Frob
