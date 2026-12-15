import Subthree.GraphSmallSections

/-! The logarithm along a segment, including the zero mass case. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

def term (a b t : ℝ) := a*(log ((1-t)*a+t*b) - log a)
def slope (a b t : ℝ) := a*((b-a)/((1-t)*a+t*b))
def fraction (a b t : ℝ) := a^2/((1-t)*a+t*b)

lemma segment_pos (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < (1-t)*a+t*b := by
  obtain ⟨hl,hu⟩ := ht
  rcases hl.eq_or_lt with rfl|hl
  · simpa using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) ha.le) (mul_pos hl hb)

lemma term_deriv (ha : 0 ≤ a) (hb : 0 < a → 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (term a b) (slope a b t) t := by
  rcases ha.eq_or_lt with rfl|ha
  · unfold term
    simpa [slope] using hasDerivAt_const (x := t) (0:ℝ)
  have hh : HasDerivAt (fun t => (1-t)*a+t*b) (b-a) t := by
    convert (((hasDerivAt_id' t).const_sub 1).mul_const a).add
      ((hasDerivAt_id' t).mul_const b) using 1
    ring
  exact ((hh.log (segment_pos ha (hb ha) ht).ne').sub_const (log a)).const_mul a

lemma slope_eq (ha : 0 ≤ a) (hb : 0 < a → 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t*slope a b t = a-fraction a b t := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [slope,fraction]
  have hh := segment_pos ha (hb ha) ht
  unfold slope fraction
  rw [← mul_div_assoc,← mul_div_assoc,eq_sub_iff_add_eq,← add_div,div_eq_iff hh.ne']
  ring


end Coupling

end Subthree.Frob
