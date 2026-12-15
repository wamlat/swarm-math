import Subthree.WitnessMassAZ

/-! The exact entropy of the affine tilt of a binary column, valid at both endpoint parameters. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

lemma binary_entropy (ν : Weights Y) (f : Y → ℝ) (hf : ∀ y, f y = 0 ∨ f y = 1)
    (hm : 0 < ν.mean f) (t : ℝ) :
    ν.mean (fun y => Ent.xlog (1+t*(f y/ν.mean f-1))) = Subthree.J (ν.mean f) t := by
  let m := ν.mean f
  let A := 1+t*(1-m)/m
  have hA : 1+t*(1/m-1) = A := by
    unfold A m
    field_simp
  have he (y) : Ent.xlog (1+t*(f y/m-1)) =
      f y * Ent.xlog A + (1-f y) * Ent.xlog (1-t) := by
    rcases hf y with h|h
    · rw [h,zero_div,show (1:ℝ)+t*(0-1) = 1-t by ring]
      ring
    rw [h,hA]
    ring
  change ν.mean (fun y => Ent.xlog (1+t*(f y/m-1))) = _
  simp only [he,Weights.mean_add,Weights.mean_sub,Weights.mean_right,Weights.mean_const]
  have hx : m * A = m+(1-m)*t := by
    unfold A m
    field_simp
  unfold Ent.xlog
  change m * (A*log A) + (1-m)*((1-t)*log (1-t)) =
    (m+(1-m)*t)*log A + (1-m)*(1-t)*log (1-t)
  rw [← mul_assoc m,hx,mul_assoc (1-m)]


end Sampling

end Subthree
