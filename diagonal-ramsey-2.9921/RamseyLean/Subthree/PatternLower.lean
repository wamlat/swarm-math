import Subthree.PatternSigned

/-! Signed lower bound for pattern-dependent multipliers with a variable envelope. The logarithmic cost is applied to the mean envelope. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

theorem lower (H : Ent.Restricted μ ν L u δ c) (hs : Ent.Density σ μ h)
    (hl : Follows label X) (hb : ∀ i y, |X i y| ≤ J y) (hk : 0 ≤ K) (hJ : ∀ y, J y ≤ K)
    (hg : UnitTest g) (ht : 0 ≤ t) :
    0 - ν.mean (fun y => g y * (J y * negative σ L y)) -
      2 * (Ent.scale u δ c * ((Ent.logBound u δ h + t)*ν.mean J +
        K*exp (-t)*Fintype.card Z)) ≤ test σ ν L g X := by
  obtain ⟨j,r,hr,hj,hx⟩ := normalize σ hl hb
  let T := fun z => Ent.adjoint σ L (r z)
  let q := fun y => g y * j (label y)
  have ha : Ent.Upper ν (Ent.adjoint σ L (fun _ => 0)) (Ent.scale u δ c)
      (Ent.logBound u δ h) := H.upper hs (fun _ => ⟨le_rfl,zero_le_one⟩)
  have hq (y) : q y ∈ Set.Icc (0:ℝ) (J y) :=
    ⟨mul_nonneg (hg y).1 (hj y).1,(mul_le_of_le_one_left (hj y).1 (hg y).2).trans (hj y).2⟩
  have hh := switching (T := T) (g := q) ha.pos hk (fun z => H.upper hs (hr z))
    (fun y => ⟨(hq y).1,(hq y).2.trans (hJ y)⟩) label t
  have hq' := ν.mean_mono (fun y => (hq y).2)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hq' (add_nonneg ha.nn ht)) le_rfl) ha.pos.le)
  have hd := ν.mean_mono fun y => signed_point (g := g) (L := L) (X := X) (J := J) (y := y)
    (r := r (label y)) σ (hj y).1 (hj y).2 (hg y).1 (fun i => hx i y)
  rw [Weights.mean_sub,Weights.mean_sub,Weights.mean_const,Weights.mean_scale] at hd
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2))).trans hd


end Pattern

end Subthree
