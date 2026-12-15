import Subthree.RunAdmissibleEntry

/-! Scaling and restriction to rectangles preserve the admissible class. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Tensor
variable {K T : Quad.Kernels R.Row}
  {x y : ∀ i, R.Row i → Vec (R.quadIndex i)}

lemma family_scale (hx : Quad.Family R.rowWeights R.pwr x) (c : ℝ) :
    Quad.Family R.rowWeights R.pwr (fun i w => c • x i w) := by
  obtain ⟨k,C,ht⟩ := hx
  refine ⟨k,C*(1+|c|^2),?_⟩
  filter_upwards [ht] with i hi
  have hm : Op (c • (1 : Matrix (R.quadIndex i) (R.quadIndex i) ℝ)) |c| := by
    intro _ _ B
    rw [Matrix.smul_mul,Matrix.one_mul,norm_smul,Real.norm_eq_abs]
  have hs : Quad.Occupies (fun w => (c • (1 : Matrix (R.quadIndex i)
      (R.quadIndex i) ℝ)) * x i w) (R.pwr i) k := by
    obtain ⟨S,hS,hz⟩ := hi.support
    exact ⟨S,hS,fun w j hj => by simp [Matrix.smul_mul,hz w j hj]⟩
  simpa only [Matrix.smul_mul,Matrix.one_mul] using hi.transform _ (abs_nonneg _) hm hs

lemma AdmissibleEntry.smul (h : R.AdmissibleEntry K) (c : ℝ) :
    R.AdmissibleEntry (c • K) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨_,_,family_scale hu c,hv,?_⟩
  filter_upwards [he] with i hi w z
  simp only [Pi.smul_apply,smul_eq_mul,real_inner_smul_left,hi]

lemma AdmissibleEntry.mask (h : R.AdmissibleEntry K) (A B : Event R.Row) :
    R.AdmissibleEntry (fun i w v => mark A i w * mark B i v * K i w v) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨_,_,family_mark hu A,family_mark hv B,?_⟩
  filter_upwards [he] with i hi w z
  rw [hi,real_inner_smul_left,real_inner_smul_right,mul_assoc]

end Subthree.Run
