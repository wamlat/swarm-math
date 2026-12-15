import Subthree.CellLevelLaw

/-! Integration of a cell-dependent linear functional commutes with refining the labels. -/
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

def value (P : Level W) (h : HasMoments μ x) (a : P.Label) := average h (P.event a)

lemma vector_lim (P : Level W) (h : HasMoments μ x) (z : P.Label → Seq (Cols I)) :
    Tendsto (fun i => (μ i).mean fun w => ⟪(z (P.tag i w)).val i,x i w⟫) U
      (𝓝 ((P.law μ).mean fun a => ⟪Ultra.image (z a),P.value h a⟫)) := by
  apply P.by_label μ (fun i w a => ⟪(z a).val i,x i w⟫)
  intro a
  change Tendsto _ U (𝓝 (prob μ (P.event a) * ⟪Ultra.image (z a),average h (P.event a)⟫))
  rw [← real_inner_smul_right,recover]
  exact h.test (z a) (indicator (P.event a))

lemma lift_test (h : HasMoments μ x) {t : Q.Label → P.Label}
    (ht : ∀ i w, t (Q.tag i w) = P.tag i w) (v : P.Label → Space (Cols I)) :
    (Q.law μ).mean (fun b => ⟪v (t b),Q.value h b⟫) =
      (P.law μ).mean (fun a => ⟪v a,P.value h a⟫) := by
  choose z hz using fun a => representative (v a)
  have he := Q.vector_lim h (fun b => z (t b))
  have hf := P.vector_lim h z
  simp_rw [ht,hz] at he
  simp_rw [hz] at hf
  exact tendsto_nhds_unique he hf


end Level

end Cells

end Subthree.Frob
