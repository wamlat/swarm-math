import Subthree.ResponseCoordinates

/-! The response of every regular array is approximable in mean square by positive matrices in one fixed trace cap. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {c η δ : ℝ}

def Near (μ : Weights W) (L : W → V → ℝ) (ν : Weights V) (x : W → Vec I)
    (c δ : ℝ) :=
  ∃ P : V → Matrix I I ℝ, (∀ y, (P y).PosSemidef) ∧ (∀ y, (P y).trace ≤ c) ∧
    ν.mean (fun y => ‖answer μ L x y - P y‖^2) ≤ δ

theorem response (D H B : ℝ) (hb : 0 < b) (hp : 0 < p) {C : ℝ} (hc : 0 ≤ C)
    (ha : 1 ≤ A) (hd : 0 < δ) :
    ∀ᶠ n : ℝ in atTop,
      ∀ {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
        {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {x : W → Vec I},
        Data μ ν L n b p D H → Signs.Fourth ν μ (Weighted.flip L) C →
          Quad.Fit μ x n A B → Near μ L ν x (b*A^2) δ := by
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hcap : 0 < b*A^2 := by positivity
  obtain ⟨η,he,hu⟩ := Signs.accuracy p C (A^4) (b*A^2) hc hp.le hd
  filter_upwards [response_test b p D H B ha (inv_nonneg.mpr he.le)
    (by positivity : 0 < η/(1+η)) he] with n hn I W V _ _ _ _ μ ν L x h hf hx
  let T (y : V) := (trace_cut (answer_symm μ L x y) hcap).some
  refine ⟨fun y => (T y).P,fun y => (T y).pos,fun y => (T y).trace,?_⟩
  exact hu hf (h.op.adj hp) (D := entriesOf x)
    (fun w => (entries_length x w).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hx.length _) _))
    (fun _ => norm_nonneg _) (cut_bound T) ((hn h hx).distance hcap he T)

end Normal
end Subthree.Ent
