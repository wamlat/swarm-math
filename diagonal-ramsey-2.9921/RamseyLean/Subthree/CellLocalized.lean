import Subthree.CellCauchy

/-! The error on a chosen cell is bounded by the energy displacement measured only on that cell. -/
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

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {t : Q.Label → P.Label} {h : HasMoments μ x} {p : ℕ → Level W} {F : Event W → G}

lemma predict_cut (P : Level W) (μ : ∀ i, Weights (W i)) (F : Event W → G)
    (a : P.Label) (f : Mask W) :
    P.predict μ F (restrict (P.event a) f) = P.integral μ f a • F (P.event a) := by
  apply ext_inner_left ℝ
  intro v
  simp only [predict,inner_sum,real_inner_smul_right]
  apply tendsto_nhds_unique (P.weighted_lim μ (restrict (P.event a) f)
    (fun b => ⟪v,F (P.event b)⟫))
  apply ((mean_lim μ (restrict (P.event a) f)).mul_const ⟪v,F (P.event a)⟫).congr'
  apply Eventually.of_forall
  intro i
  simp only [← Weights.mean_right]
  apply congrArg (μ i).mean
  funext w
  by_cases he : P.tag i w = a
  · simp only [he]
  simp [restrict,mark,event,he]

lemma local_difference (μ : ∀ i, Weights (W i)) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (F : Event W → G) {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1) (E : Event W) :
    ‖Q.predict μ F (restrict E f) - P.predict μ F (restrict E f)‖^2 ≤
      prob μ E * ∑ d, Q.integral μ (indicator E) d *
        ‖F (Q.event d) - F (P.event (t d))‖^2 := by
  rw [predict_difference μ ht]
  have hg (d) : |Q.integral μ (restrict E f) d| ≤ 1 * Q.integral μ (indicator E) d := by
    rw [one_mul]
    exact Q.integral_cut μ E hf d
  apply (predict_cs (Q.integral_mark μ E) hg _).trans_eq
  simp only [integral_sum,one_pow,one_mul,prob]


end Level

end Cells

end Subthree.Frob
