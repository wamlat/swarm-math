import Subthree.BiasTags

/-! Translate labelled products to the mixed moments of a count variable and one Gaussian projection. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]
variable {s : A → Bool} {r n : ℕ}


def couple (N Z : Ω → ℝ) (j : Bool) := if j then N else Z

omit [MeasurableSpace Ω] in
lemma tag_monomial (N Z : Ω → ℝ) (r n : ℕ) (ω : Ω) :
    monomial (couple N Z) (tags r n) ω = N ω ^ r * Z ω ^ n := by
  simp [monomial,Fintype.prod_sum_type,tags,couple]

omit [DecidableEq A] in
theorem word_moment (ν : Measure Ω) (N Z : Ω → ℝ)
    (hr : mult s true = r) (hn : mult s false = n) :
    rawMoment ν (couple N Z) s = moments ν N Z r n := by
  obtain ⟨e,he⟩ := tag_equiv hr hn
  rw [← raw_rename e he,rawMoment]
  simp only [tag_monomial,moments]

def joint (ν : Measure Ω) (N Z : Ω → ℝ) (i n : ℕ) :=
  cumulant ν (couple N Z) (tags (i+1) n)

end Subthree.Frob.Loeb.Bias
