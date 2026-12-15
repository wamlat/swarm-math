import Subthree.WickPartitions

/-! A common refinement preserves exhausting energy and all the Gaussian conclusions for each observation. -/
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

variable {q : ℕ → Level W}

omit [∀ i, Fintype (W i)] in
lemma finer_join {P Q R S : Level W} (hp : P.Finer Q) (hr : R.Finer S) :
    (P.join R).Finer (Q.join S) := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨u,hu⟩ := hr
  exact ⟨Prod.map t u,fun i w => Prod.ext (ht i w) (hu i w)⟩

lemma refine_energy (hp : Exhausts h p b)
    (hn : ∀ {k l}, k ≤ l → (q l).Finer (q k)) (hr : ∀ k, (q k).Finer (p k)) :
    Exhausts h q b :=
  ⟨hn,hp.upper,tendsto_of_tendsto_of_tendsto_of_le_of_le hp.approaches
    tendsto_const_nhds (fun k => (hr k).mono h) (fun _ => hp.upper _)⟩

theorem of_energy (hd : Diffuse μ x) (hp : Exhausts (h.rows Bool) p b)
    (hu : Uniform (h.rows Bool) M)
    (hc : ∀ A : Type, ∀ [Fintype A] [DecidableEq A] [Nonempty A], Captured h A) :
    Gaussian h p := by
  refine ⟨hp.nested,?_,?_⟩
  · intro A _ _ _
    exact prediction hd hp hu (hc A)
  intro A _ _ _
  exact accurate hd hp hu (hc A)


end Wick

end Subthree.Frob
