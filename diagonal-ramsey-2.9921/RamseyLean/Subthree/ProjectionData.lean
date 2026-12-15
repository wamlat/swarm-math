import Subthree.SineTest

/-! In weighted coordinates, D is the adjoint kernel of a contraction
divided by the square root of the scale. Its average energy is at most one. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}
variable {s K : ℝ}

structure Probe (ν : Weights V) (D : V → I → ℝ) (s : ℝ) : Prop where
  size : ν.mean (fun y => lengthSq (D y)) ≤ 1
  op : ∀ v, s * ν.mean (fun y => dot v (D y) ^ 2) ≤ lengthSq v

def imageRow (ν : Weights V) (L : W → V → ℝ) (D : V → I → ℝ) (i : W) (l : I) :=
  ν.mean (fun y => L i y * D y l)

omit [Fintype W] in
lemma adjoint_identity (ν : Weights V) (L : W → V → ℝ) (D : V → I → ℝ) (i : W) :
    ν.mean (fun y => L i y * dot (imageRow ν L D i) (D y)) = lengthSq (imageRow ν L D i) := by
  simp only [dot,mul_sum,Labels.mean_fin,lengthSq]
  apply sum_congr rfl
  intro l _
  simp only [mul_left_comm (L _ _) (imageRow _ _ _ _ _),Weights.mean_scale,sq]
  rfl

omit [Fintype W] in
lemma Probe.linear (hd : Probe ν D s) (hk : 0 ≤ K) (hl : ∀ i y, |L i y| ≤ K*s)
    (θ : ℝ) (i : W) :
    θ/2 * lengthSq (imageRow ν L D i) ≤
      ν.mean (fun y => L i y * (1+sin (θ * dot (imageRow ν L D i) (D y))/2)) -
        ν.mean (L i) + K*θ^2 * lengthSq (imageRow ν L D i) := by
  have he := ν.mean_mono (fun y => linearize (hl i y) θ (dot (imageRow ν L D i) (D y)))
  rw [Weights.mean_scale,adjoint_identity,Weights.mean_add,Weights.mean_sub,
    Weights.mean_scale] at he
  apply he.trans
  apply add_le_add le_rfl
  rw [show K*s*θ^2 = K*θ^2*s by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd.op _) (by positivity)

end Subthree.Signs
