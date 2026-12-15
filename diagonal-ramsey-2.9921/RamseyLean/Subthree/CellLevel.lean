import Subthree.GraphCellMoments

/-! Finite partitions with a common label set for all graph indices. Joining two levels preserves both observations. -/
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

structure Level (W : ℕ → Type) where
  Label : Type
  [fin : Fintype Label]
  tag : ∀ i, W i → Label

attribute [instance] Level.fin

namespace Level
variable {P Q R : Level W}

def event (P : Level W) (a : P.Label) : Event W := fun i => {w | P.tag i w = a}

def Finer (Q P : Level W) : Prop :=
  ∃ t : Q.Label → P.Label, ∀ i w, t (Q.tag i w) = P.tag i w

omit [∀ i, Fintype (W i)] in
lemma refl (P : Level W) : P.Finer P := ⟨id,fun _ _ => rfl⟩

omit [∀ i, Fintype (W i)] in
lemma Finer.trans (h : R.Finer Q) (g : Q.Finer P) : R.Finer P := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨v ∘ u,fun i w => (congrArg v (hu i w)).trans (hv i w)⟩

def join (P Q : Level W) : Level W where
  Label := P.Label × Q.Label
  tag i w := (P.tag i w,Q.tag i w)

omit [∀ i, Fintype (W i)] in
lemma left (P Q : Level W) : (P.join Q).Finer P := ⟨Prod.fst,fun _ _ => rfl⟩

omit [∀ i, Fintype (W i)] in
lemma right (P Q : Level W) : (P.join Q).Finer Q := ⟨Prod.snd,fun _ _ => rfl⟩

lemma by_label (μ : ∀ i, Weights (W i)) (P : Level W)
    (g : ∀ i, W i → P.Label → ℝ) (t : P.Label → ℝ)
    (hg : ∀ a, Tendsto (fun i => (μ i).mean fun w =>
      mark (P.event a) i w * g i w a) U (𝓝 (t a))) :
    Tendsto (fun i => (μ i).mean fun w => g i w (P.tag i w)) U (𝓝 (∑ a, t a)) := by
  apply (tendsto_finsetSum univ (fun a _ => hg a)).congr'
  apply Eventually.of_forall
  intro i
  simp only [Residual.Flat.sum_mean]
  apply congrArg (μ i).mean
  funext w
  rw [Finset.sum_eq_single (P.tag i w)]
  · simp [mark,event]
  · intro j _ hj
    simp [mark,event,Ne.symm hj]
  simp


end Level

end Cells

end Subthree.Frob
