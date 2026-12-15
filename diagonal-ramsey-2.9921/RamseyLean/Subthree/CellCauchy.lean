import Subthree.CellVariation

/-! Weighted vector predictions converge in norm for every bounded row multiplier. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {t : Q.Label → P.Label} {h : HasMoments μ x} {p : ℕ → Level W} {F : Event W → G}

theorem Exhausts.cauchy (hp : Exhausts h p b) (hs : Stable h F c) (f : Mask W) :
    CauchySeq (fun l => (p l).predict μ F f) := by
  obtain ⟨N,hN⟩ := f.bound
  have hl := ((hp.approaches.const_sub b).const_mul (c^2)).const_mul (N^2)
  rw [sub_self,mul_zero,mul_zero] at hl
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (pow_pos he 2))).exists
  refine ⟨k,fun l hkl => ?_⟩
  rw [dist_eq_norm]
  have hle := (hs.difference (hp.nested hkl) hN).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub (hp.upper (p l)) le_rfl) (sq_nonneg c)) (sq_nonneg N))
  exact lt_of_not_ge fun hh => (hle.trans_lt hk).not_ge (pow_le_pow_left₀ he.le hh 2)

theorem Exhausts.converges [CompleteSpace G] (hp : Exhausts h p b)
    (hs : Stable h F c) (f : Mask W) :
    ∃ v, Tendsto (fun l => (p l).predict μ F f) atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (hp.cauchy hs f)


end Level

end Cells

end Subthree.Frob
