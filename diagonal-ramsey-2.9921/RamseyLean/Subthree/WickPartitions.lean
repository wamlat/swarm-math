import Subthree.WickPrediction

/-! Section 25. A single sequence of nested finite refinements predicts all positive orders, uniformly over all within-cell weights. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

structure Gaussian (h : HasMoments μ x) (p : ℕ → Level W) : Prop where
  nested : ∀ {k l}, k ≤ l → (p l).Finer (p k)
  predict : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
    Predicts μ p (model (candidate A h)) (actual (h.rows A))
  finite : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
    Accurate μ (rowPower A x) p (candidate A h)

theorem partitions (hd : Diffuse μ x) (hu : Uniform (h.rows Bool) M)
    (hc : ∀ A : Type, ∀ [Fintype A] [DecidableEq A] [Nonempty A], Captured h A)
    (P : Level W) :
    ∃ p : ℕ → Level W, (∀ l, (p l).Finer P) ∧ Gaussian h p := by
  obtain ⟨p,b,hp,he,_⟩ := P.refinements hu
  refine ⟨p,hp,he.nested,?_,?_⟩
  · intro A _ _ _
    exact prediction hd he hu (hc A)
  intro A _ _ _
  exact accurate hd he hu (hc A)

theorem subgaussian (h : HasMoments μ x) (hd : Diffuse μ x) (hg : Growth μ x 1)
    (P : Level W) :
    ∃ p : ℕ → Level W, (∀ l, (p l).Finer P) ∧ Gaussian h p := by
  obtain ⟨M,_,hu⟩ := growth_uniform h hd hg
  apply partitions hd hu _ P
  intro A _ _ _
  exact subgaussian_pairings h hd hg


end Wick

end Subthree.Frob
