import Subthree.FullContraction

/-! The full coefficient gives a process in the output space with the required list energy bound. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

variable {N L₀ H : ℝ} 

def finish (Z : Matrix J (A → I) ℝ) (u : Table A I) := output Z*expand u univ

def predictedRows (t : W → Table A I) (Z : Matrix J (A → I) ℝ) : Coupling.Lists W J :=
  fun _ l => finish Z (total t l)

omit [Fintype J] in
lemma RowCentered.output_process (h : RowCentered μ t) (Z : Matrix J (A → I) ℝ)
    (ha : (univ : Finset A).Nonempty) :
    Process μ (predictedRows t Z) (fun w => finish Z (t w)) :=
  (h.process ha).map (output Z)

lemma output_cost (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ) (n : ℕ) :
    energy (draws n μ) (predictedRows t Z n) = multiple μ t Z univ n := by
  simp only [energy,predictedRows,finish,output_norm,multiple,rows]

lemma Prepared.output_bound (h : Prepared μ t Z b c d)
    (ha : (univ : Finset A).Nonempty)
    (hl : 1 ≤ L₀) (hn : n*L₀ ≤ N) (hb : n*b ≤ 1) (hz : ‖Z‖ ≤ H*N) :
    energy (draws n μ) (predictedRows t Z n) ≤ (c*d*H + overhead A c d)*(n*N) :=
  (output_cost _ _ _ _).trans_le (h.list_cost ha hl hn hb hz)

end Slots

end Subthree.Frob
