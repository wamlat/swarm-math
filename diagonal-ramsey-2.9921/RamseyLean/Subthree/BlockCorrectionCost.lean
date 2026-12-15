import Subthree.BlockCorrection

/-! The price of a single block correction is uniform over all containing blocks. -/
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

def upperPrice (c : ℝ) (G H : ℕ → ℝ) :=
  c*(c*(devEnvelope G 2 + 1))*(productEnvelope (correctionEnvelope G) H 2 + 1)

def changePrice (a b c : ℝ) (G H : ℕ → ℝ) :=
  2*(upperPrice c G H + lossPrice a b c G H)

lemma Correction.cost (h : Correction μ x Q P G a N L₀)
    {v : W → Vec J} (hv : Envelope μ v H) (hl : 0 < L₀) (hn : L₀ ≤ N)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ho : Op Z c) (hf : Op (front Z e) c)
    (hz : ‖Z‖ ≤ b*N) :
    energy μ (fun i => Z*Tensor.box e (correction μ Q P x i) (v i)) ≤
      changePrice a b c G H * N/L₀ := by
  have he : Envelope μ (projectRows Q x) G := h.source.map h.low.proj.bound
  obtain ⟨R,hr,hm,hs⟩ := h.high.support ((le_div_iff₀ hl).mpr (by simpa using hn))
    (he.dev.nonneg 2)
  have hu := supported_cost ho hf hc (he.correct h.high.proj) hv hr hs hm
  rw [correction_split]
  exact energy_box_add (a := upperPrice c G H)
    (hu.trans_eq (by unfold upperPrice; ring))
    (discarded_cost hl ha hc ho hz e (h.low.envelope h.source) hv h.low.loss)

end Slots

end Subthree.Frob
