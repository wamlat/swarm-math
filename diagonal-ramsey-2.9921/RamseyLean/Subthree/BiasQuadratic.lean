import Subthree.RunCountSample

/-! Quadratics are closed under finite sums and under multiplication by a constant function. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}

def QuadForm (f : ℝ → ℝ) := ∃ a b c : ℝ, ∀ t, f t = a + b*t + c*t^2

def Flat (f : ℝ → ℝ) := ∀ t, f t = f 0

lemma QuadForm.const (a : ℝ) : QuadForm (fun _ => a) :=
  ⟨a,0,0,by simp⟩

lemma QuadForm.add (hf : QuadForm f) (hg : QuadForm g) : QuadForm (fun t => f t + g t) := by
  obtain ⟨a,b,c,he⟩ := hf
  obtain ⟨x,y,z,hh⟩ := hg
  exact ⟨a+x,b+y,c+z,fun t => by dsimp only; rw [he,hh]; ring⟩

lemma QuadForm.mul_const (hf : QuadForm f) (hg : Flat g) :
    QuadForm (fun t => f t * g t) := by
  obtain ⟨a,b,c,he⟩ := hf
  exact ⟨a*g 0,b*g 0,c*g 0,fun t => by dsimp only; rw [he,hg t]; ring⟩

lemma QuadForm.const_mul (hf : Flat f) (hg : QuadForm g) :
    QuadForm (fun t => f t * g t) := by
  simpa only [mul_comm] using hg.mul_const hf

lemma QuadForm.sum {I : Type} (s : Finset I) {F : I → ℝ → ℝ}
    (h : ∀ i ∈ s, QuadForm (F i)) : QuadForm (fun t => ∑ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Subthree.Frob.Loeb.Bias
