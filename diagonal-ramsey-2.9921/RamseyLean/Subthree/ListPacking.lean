import Subthree.ExtractChain

/-! The coefficient space of dimension n cubed contains enough
coordinates for any fixed finite collection of lists. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq J]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

omit [Fintype J] in
lemma empty_form (μ : Weights W) (hn : 0 < n) :
    Form μ (0 : Matrix W J ℝ) n 1 1 := by
  let e : Empty ↪ J := ⟨Empty.elim,fun i => i.elim⟩
  refine ⟨Empty,inferInstance,e,fun _ _ => 0,?_,?_⟩
  · refine ⟨hn,by decide,zero_lt_one,by simp,fun _ l => l.elim,fun _ l => l.elim,
      fun l => l.elim,fun _ => by simp,?_⟩
    intro S _ p hp
    simp [partialSum,Weights.mean,zero_pow hp.ne']
  ext w j
  simp [Matrix.mul_apply]

end Padded
end Subthree.Frob
end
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

def Room (J : ℕ → Type) [∀ i, Fintype (J i)] (n : ℕ → ℕ) :=
  ∀ k : ℕ, ∀ᶠ i in U, k * (n i)^2 ≤ Fintype.card (J i)

abbrev Slots (n : ℕ → ℕ) (i : ℕ) := Fin ((n i)^3)

lemma cubic (hn : Tendsto n U atTop) : Room (Slots n) n := by
  intro k
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with i hi
  change _ ≤ Fintype.card (Fin ((n i)^3))
  rw [Fintype.card_fin,pow_succ (n i) 2,mul_comm ((n i)^2)]
  exact Nat.mul_le_mul_right _ hi

lemma combine (hr : Room J n) {A B : Generator W J n}
    (ha : A ∈ family μ J n) (hb : B ∈ family μ J n) :
    ∃ T ∈ family μ J n, T.Extracts A ∧ T.Extracts B := by
  obtain ⟨k,C,hk⟩ := ha
  obtain ⟨m,D,hm⟩ := hb
  have h := (hk.and (hm.and (hr (k+m)))).mono
    fun i hi => hi.1.pack hi.2.1 hi.2.2
  obtain ⟨X,hX⟩ := witnesses h
  obtain ⟨T,ht,hT⟩ := realize (hX.mono fun _ hi => hi.1)
  refine ⟨T,ht,extracts ?_,extracts ?_⟩
  · rw [hT]
    exact hX.mono fun _ hi => hi.2.1
  rw [hT]
  exact hX.mono fun _ hi => hi.2.2

theorem packed (hn : Tendsto n U atTop) (hr : Room J n) (s : Finset ↥(family μ J n)) :
    ∃ T ∈ family μ J n, ∀ A ∈ s, T.Extracts A.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : ∀ᶠ i in U, Form (μ i) (0 : Mats W J i) (n i) 1 1 :=
      (hn.eventually (eventually_gt_atTop (0:ℕ))).mono fun _ hi => empty_form _ hi
    obtain ⟨T,ht,_⟩ := realize h
    exact ⟨T,ht,by simp⟩
  | @insert A s _ ih =>
    obtain ⟨T,ht,hT⟩ := ih
    obtain ⟨B,hb,hA,hB⟩ := combine hr A.property ht
    refine ⟨B,hb,?_⟩
    intro X hx
    rcases mem_insert.mp hx with rfl|hs
    · exact hA
    exact hB.trans (hT X hs)

end Padded
end Subthree.Frob
