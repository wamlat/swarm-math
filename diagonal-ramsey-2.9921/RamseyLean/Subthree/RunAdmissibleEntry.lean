import Subthree.LoebJoinedEntry

/-! Admissible rectangular Gram entries are closed under addition without increasing the prescribed ambient dimension. -/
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
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {x y : ∀ i, R.Row i → Vec (I i)}

def AdmissibleEntry (R : Run P) (K : Quad.Kernels R.Row) : Prop :=
  ∃ x y : ∀ i, R.Row i → Vec (R.quadIndex i),
    Quad.Family R.rowWeights R.pwr x ∧ Quad.Family R.rowWeights R.pwr y ∧
    ∀ᶠ i in U, ∀ w v, K i w v = ⟪x i w,y i v⟫

variable {K T : Quad.Kernels R.Row}

lemma AdmissibleEntry.zero (R : Run P) : R.AdmissibleEntry 0 := by
  have h := Quad.Family.zeros R.rowWeights R.quadIndex R.pwr_limit
  exact ⟨_,_,h,h,Eventually.of_forall fun _ _ _ => by simp⟩

lemma AdmissibleEntry.add (h : R.AdmissibleEntry K) (g : R.AdmissibleEntry T) :
    R.AdmissibleEntry (K + T) := by
  obtain ⟨x,y,⟨k,a,hx⟩,⟨l,b,hy⟩,hk⟩ := h
  obtain ⟨u,v,⟨m,c,hu⟩,⟨t,e,hv⟩,ht⟩ := g
  have hh := (hx.and (hy.and (hu.and (hv.and (Quad.room R.pwr_limit (k+l+(m+t))))))).mono
    fun _ h => pack_entries h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  obtain ⟨x',hb⟩ := Ultra.witnesses hh
  obtain ⟨y',ha⟩ := Ultra.witnesses hb
  refine ⟨x',y',⟨_,_,ha.mono fun _ h => h.1⟩,⟨_,_,ha.mono fun _ h => h.2.1⟩,?_⟩
  filter_upwards [ha,hk,ht] with i hi h1 h2 w z
  simp only [Pi.add_apply,h1,h2,hi.2.2]

end Subthree.Run
