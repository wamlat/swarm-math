import Subthree.RootedRestricted

/-! An event visible at a finite level factors out of every conditional vector at that level. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

variable (h : HasMoments μ x) (T : Event W)

def binary (T : Event W) : Level W where
  Label := Bool
  tag i w := decide (w ∈ T i)

def visible (T : Event W) (P : Level W) (f : P.Label → ℝ) :=
  ∀ i w, mark T i w = f (P.tag i w)

omit [∀ i, Fintype (W i)] in
lemma eventually_visible : ∀ᶠ P : Level W in atTop, ∃ f, visible T P f := by
  filter_upwards [eventually_ge_atTop (binary T)] with P hP
  obtain ⟨t,ht⟩ := (show P.Finer (binary T) from hP)
  refine ⟨fun a => if t a = true then 1 else 0,?_⟩
  intro i w
  simp only [ht,binary,mark,decide_eq_true_eq]

lemma cut_value (P : Level W) {f : P.Label → ℝ} (hf : visible T P f) (a : P.Label) :
    P.value (cut_moments h T) a = f a • P.value h a := by
  have ht : (cut_moments h T).weighted (Cells.indicator (P.event a)) =
      f a • h.weighted (Cells.indicator (P.event a)) := by
    apply Ultra.Seq.ext
    intro i
    change moment (μ i) (cut T x i) (mark (P.event a) i) =
      f a • moment (μ i) (x i) (mark (P.event a) i)
    unfold moment meanVec
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro w _
    by_cases hw : P.tag i w = a
    · simp only [cut,smul_smul]
      rw [hf i w,hw]
      congr 1
      ring
    simp [mark,Level.event,hw]
  rw [Level.value,Level.value,average,average,total,total,ht,Ultra.image_smul,smul_comm]

end Subthree.Frob.Tensor.Rooted
