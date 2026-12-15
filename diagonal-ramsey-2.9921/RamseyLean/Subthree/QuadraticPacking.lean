import Subthree.QuadraticGenerators

/-! Pack any finite family of quadratic generators in the common
ambient square. Only linearly many single slots are active. -/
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

variable [∀ i, DecidableEq (I i)]

def Room (I : ℕ → Type) [∀ i, Fintype (I i)] (n : ℕ → ℕ) :=
  ∀ k : ℕ, ∀ᶠ i in U, k * n i ≤ Fintype.card (I i)

abbrev Index (n : ℕ → ℕ) (i : ℕ) := Fin ((n i)^2)

lemma room (hn : Tendsto n U atTop) : Room (Index n) n := by
  intro k
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with i hi
  simpa only [Index,Fintype.card_fin,pow_two] using Nat.mul_le_mul_right (n i) hi

lemma pack (hr : Room I n) {A B : Generator W (IJ I) n}
    (ha : A ∈ family μ I n) (hb : B ∈ family μ I n) :
    ∃ T ∈ family μ I n, T.Extracts A ∧ T.Extracts B := by
  obtain ⟨x,⟨k,C,hx⟩,hA⟩ := ha
  obtain ⟨y,⟨m,D,hy⟩,hB⟩ := hb
  have hu := (hx.and (hy.and (hr (k+m)))).mono fun _ hi => hi.1.pack hi.2.1 hi.2.2
  obtain ⟨z,hz⟩ := witnesses hu
  have hv : Family μ n z := ⟨_,_,hz.mono fun _ hi => hi.1⟩
  obtain ⟨T,ht,he⟩ := hv.realize
  refine ⟨T,ht,Padded.extracts ?_,Padded.extracts ?_⟩
  · rw [he,hA]
    exact hz.mono fun i hi => hi.2.1.square (μ i)
  rw [he,hB]
  exact hz.mono fun i hi => hi.2.2.square (μ i)

theorem packed (hn : Tendsto n U atTop) (hr : Room I n) (s : Finset ↥(family μ I n)) :
    ∃ T ∈ family μ I n, ∀ A ∈ s, T.Extracts A.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T,ht,_⟩ := (Family.zeros μ I hn).realize
    exact ⟨T,ht,by simp⟩
  | @insert A s _ ih =>
    obtain ⟨T,ht,hT⟩ := ih
    obtain ⟨B,hb,hA,hB⟩ := pack hr A.property ht
    refine ⟨B,hb,?_⟩
    intro X hx
    rcases mem_insert.mp hx with rfl|hs
    · exact hA
    exact hB.trans (hT X hs)

end Quad
end Subthree.Frob
