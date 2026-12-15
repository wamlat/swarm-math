import Subthree.SumCorrection

/-! Center the retained part of a block and separate the two contributions to its change. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq I]

def refined (μ : Weights W) (Q P : Matrix I I ℝ) (x : W → Vec I) :=
  trimmed μ P (projectRows Q x)

def correction (μ : Weights W) (Q P : Matrix I I ℝ) (x : W → Vec I) (i : W) :=
  refined μ Q P x i - x i

omit [DecidableEq I] in
structure Correction (μ : Weights W) (x : W → Vec I) (Q P : Matrix I I ℝ)
    (G : ℕ → ℝ) (a N L₀ : ℝ) : Prop where
  source : Envelope μ x G
  low : Lower μ x Q L₀ a
  high : Upper μ (projectRows Q x) P (N/L₀) (devEnvelope G 2)

lemma Correction.envelope (h : Correction μ x Q P G a N L₀) :
    Envelope μ (correction μ Q P x) (correctionEnvelope G) :=
  ((h.source.map h.low.proj.bound).trim h.high.proj).sub h.source

lemma correction_split (μ : Weights W) (Q P : Matrix I I ℝ) (x : W → Vec I) :
    correction μ Q P x = fun i => adjustment μ P (projectRows Q x) i + lost Q x i := by
  funext i
  rw [correction,refined,adjustment,lost,projectRows,sub_add_sub_cancel]

omit [Fintype W] in
lemma project_id (x : W → Vec I) : projectRows 1 x = x := by
  funext i
  rw [projectRows,Matrix.one_mul]

lemma correction_id (μ : Weights W) (P : Matrix I I ℝ) (x : W → Vec I) :
    correction μ 1 P x = adjustment μ P x := by
  funext i
  rw [correction,refined,project_id,adjustment]

end Slots

end Subthree.Frob
