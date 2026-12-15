import Subthree.RunLossShift

/-! Once the root pairing vanishes, the summed absolute error between deleted scores and finite local marks is arbitrarily small. The count index is chosen after the threshold. -/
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
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}
variable (C : CountChoice R E)

def CountChoice.LocalLoss :=
  ∀ q j, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ m in atTop, ∀ᶠ i in U,
    C.absoluteLoss q k m j i ≤ ε

theorem CountChoice.local_loss (hr : C.RootEstimate) : C.LocalLoss := by
  intro q j ε he
  have ht := Ultra.allowance_limit.mul_const (C.massCap q)
  rw [zero_mul] at ht
  obtain ⟨r,h⟩ := (ht.eventually (ge_mem_nhds (half_pos he))).exists
  let t := Ultra.allowance r
  have hp : 0 < t := Ultra.allowance_pos r
  have hc : t^2 * C.massCap q ≤ t * (ε/2) := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h hp.le
  let δ := t * ε / 14
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [lost_cauchy (T := C.sideList q true) (S := C.sideList q false)
    (R := R) rfl rfl j hd] with k hk
  filter_upwards [C.intermediate hr q k j hd] with m hm
  obtain ⟨n,hn,hk'⟩ := (hm.and (eventually_ge_atTop k)).exists
  filter_upwards [hn,hk n hk',C.shift q k m n j (Labels.tolerance_le r)] with i hi hl hs
  have h1 : C.stepLoss q k n j i ≤ δ := hl.le
  apply le_of_mul_le_mul_left _ hp
  refine hs.trans ((add_le_add (add_le_add hc h1)
    (mul_le_mul_of_nonneg_left hi (by norm_num))).trans_eq ?_)
  unfold δ
  ring

end Subthree.Run
