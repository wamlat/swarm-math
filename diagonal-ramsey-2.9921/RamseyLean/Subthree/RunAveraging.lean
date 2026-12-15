import Subthree.RunAbundance

/-! Section 32. The fixed power test implies the uniform rectangle bound by a finite energy increment. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}


def RectangleBound (R : Run P) (K : R.Scores) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∀ A B : Finset (R.Row i),
    rect (R.rowWeights i) (R.rowWeights i) (K i) A B ≤
      D * (ES.mass (R.rowWeights i) A * ES.mass (R.rowWeights i) B) + ε

theorem Power.rectangles (h : R.Power H K D) (hh : R.Abundant H) (hd : 0 ≤ D)
    (hk : R.InRange K M) (hm : 1 ≤ M) : R.RectangleBound K D := by
  intro η hη
  let ε := η/2
  have he : 0 < ε := half_pos hη
  obtain ⟨k,hk'⟩ := Averaging.length hd he (zero_lt_one.trans_le hm)
  obtain ⟨a,ha,hh⟩ := hh k
  obtain ⟨d,n,hp,hn,hg⟩ := Averaging.tolerance hk' a
  have hx : D^k < (ε/M)*(D+ε)^k - k*M^k*d/a := by linarith only [hg]
  filter_upwards [hh (enlargement ε M n),h.uniform k (tupleBound ε M a n k) _ hx] with i hu hi
  intro A B
  by_contra! hf
  have hv : D * (ES.mass (R.rowWeights i) A * ES.mass (R.rowWeights i) B) + 2*ε ≤
      rect (R.rowWeights i) (R.rowWeights i) (K i) A B := by
    rw [show 2*ε = η by unfold ε; ring]
    exact hf.le
  obtain ⟨u,hr,hs,hc⟩ := hu
  obtain ⟨τ,hτ,hy,hl⟩ := violation (hk i) hm he hd ha hp.le hn hr hc hv
  have ht := hi τ hτ fun v hv => hs v (hy v hv)
  linarith only [ht,hl]

theorem FreePower.rectangles (h : R.FreePower K D) (hd : 0 ≤ D)
    (hk : R.InRange K M) (hm : 1 ≤ M) : R.RectangleBound K D :=
  Power.rectangles h R.abundant_free hd hk hm

theorem CliquePower.rectangles (h : R.CliquePower j K D) (hd : 0 ≤ D)
    (hk : R.InRange K M) (hm : 1 ≤ M) : R.RectangleBound K D :=
  Power.rectangles h (R.abundant_clique j) hd hk hm

end Subthree.Run
