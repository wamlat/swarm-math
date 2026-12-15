import Subthree.CellEnergy

/-! Nested finite refinements above an arbitrary initial level with energy tending to its global supremum. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

structure Exhausts (h : HasMoments μ x) (p : ℕ → Level W) (b : ℝ) : Prop where
  nested : ∀ {k l}, k ≤ l → (p l).Finer (p k)
  upper : ∀ Q : Level W, Q.energy h ≤ b
  approaches : Tendsto (fun l => (p l).energy h) atTop (𝓝 b)

def refine (P : Level W) (q : ℕ → Level W) : ℕ → Level W
  | 0 => P.join (q 0)
  | k+1 => (refine P q k).join (q (k+1))

omit [∀ i, Fintype (W i)] in
lemma refine_nested (P : Level W) (q : ℕ → Level W) {k l : ℕ} (h : k ≤ l) :
    (P.refine q l).Finer (P.refine q k) := by
  induction l, h using Nat.le_induction with
  | base => exact refl _
  | succ l _ ih => exact (left _ _).trans ih

theorem refinements (P : Level W) {h : HasMoments μ x} (hu : Uniform h M) :
    ∃ (p : ℕ → Level W) (b : ℝ), (∀ k, (p k).Finer P) ∧ Exhausts h p b ∧ b ≤ M^2 := by
  let f := fun Q : Level W => Q.energy h
  have hb : M^2 ∈ upperBounds (Set.range f) := by
    rintro _ ⟨Q,rfl⟩
    exact Q.energy_le hu
  have ht := isLUB_csSup (Set.range_nonempty_iff_nonempty.mpr ⟨P⟩ : (Set.range f).Nonempty)
    ⟨_,hb⟩
  obtain ⟨v,_,hv,hm⟩ := exists_seq_tendsto_sSup
    (show (Set.range f).Nonempty from ⟨_,P,rfl⟩) ⟨_,hb⟩
  choose q hq using hm
  have hl (k) : (P.refine q k).Finer (q k) := by
    cases k <;> exact right _ _
  have hu' (Q : Level W) : Q.energy h ≤ sSup (Set.range f) := ht.1 (Set.mem_range_self Q)
  refine ⟨P.refine q,_,fun k => (P.refine_nested q (Nat.zero_le k)).trans (left P (q 0)),
    ⟨fun hkl => P.refine_nested q hkl,hu',?_⟩,ht.2 hb⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hv tendsto_const_nhds _ (fun _ => hu' _)
  intro k
  rw [← hq k]
  exact (hl k).mono h


end Level

end Cells

end Subthree.Frob
