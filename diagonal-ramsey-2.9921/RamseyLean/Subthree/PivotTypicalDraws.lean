import Subthree.PivotTypical

/-! Simultaneous selection over finitely many tests and all pivot coordinates. -/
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

variable {E : Event W} {f g e q : ∀ i, W i → ℝ}

variable {P Q : (∀ i, W i) → Prop}
open Observe

lemma Typical.all {L : Type} [Fintype L] {p : L → (∀ i, W i) → Prop}
    (h : ∀ l, Typical μ (p l)) : Typical μ (fun w => ∀ l, p l w) := by
  suffices hh : ∀ S : Finset L, Typical μ (fun w => ∀ l ∈ S, p l w) by
    simpa only [mem_univ,forall_const] using hh univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact Typical.pure _ (by simp)
  | @insert a S _ ih =>
    exact ((h a).and ih).mono fun w hw l hl =>
      (mem_insert.mp hl).elim (fun he => he.symm ▸ hw.1) (hw.2 l)

lemma Typical.coordinates (h : Typical μ P) (k : ℕ) :
    Typical (fun i => draws k (μ i)) (fun v => ∀ l : Fin k, P fun i => v i l) := by
  obtain ⟨e,hn,ht,hw⟩ := h
  apply Typical.all
  intro l
  refine ⟨fun i v => e i (v l),fun i _ => hn i _,?_,fun v => hw (fun i => v i l)⟩
  simp only [Coupling.draws_coordinate]
  exact ht

lemma Typical.dominate (h : Typical μ P) {σ : ∀ i, Weights (W i)} {D : ℝ}
    (hd : ∀ᶠ i in U, Ent.Density (σ i) (μ i) D) : Typical σ P := by
  obtain ⟨e,hn,ht,hw⟩ := h
  exact ⟨e,hn,change_mean_zero hd hn ht,hw⟩

lemma Typical.select (h : Typical μ P) (hp : 0 < prob μ E)
    (hq : ∀ i w, 0 ≤ q i w) (hb : Bounded fun i => (μ i).mean (q i)) :
    ∃ w : ∀ i, W i, (∀ᶠ i in U, w i ∈ E i) ∧ Bounded (fun i => q i (w i)) ∧ P w := by
  obtain ⟨e,hn,ht,hw⟩ := h
  obtain ⟨w,hs,hd,he⟩ := select_two hp hq hn hb ht
  exact ⟨w,hs,hd,hw w he⟩

end Cells

end Subthree.Frob
