import Subthree.LoebSignedSquares

/-! A positive sum of centred squares is at least as accurate in mean square as every signed square sum from this block. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {Q : Ω → ℝ}

omit [IsProbabilityMeasure ν] in
lemma error_le (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) (hq : MemLp Q 2 ν)
    (ha : (∫ ω, (X-Q) ω * Y ω ∂ν) = 0)
    (hb : (∫ ω, (X-Q) ω * X ω ∂ν) = 0) :
    second ν (X-Q) ≤ second ν (Y-Q) := by
  have ho : (∫ ω, (X-Q) ω * (Y-X) ω ∂ν) = 0 := by
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (f := fun ω => (X ω - Q ω) * Y ω)
      (g := fun ω => (X ω - Q ω) * X ω) ((hx.sub hq).integrable_mul hy)
      ((hx.sub hq).integrable_mul hx)]
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  have ht := variance_add (hx.sub hq) (hy.sub hx) ho
  have he (ω) : (X-Q) ω + (Y-X) ω = (Y-Q) ω := by simp only [Pi.sub_apply]; ring
  simp_rw [he] at ht
  exact le_trans (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) ht.ge

theorem square_best (h : Family ν H) (hq : MemLp Q 2 ν) (hz : (∫ ω, Q ω ∂ν) = 0)
    (hp : SquareTests ν H Q) :
    ∃ M : Matrix J J ℝ, ∀ (c : J → ℝ) (b : ℝ),
      second ν (centeredSquares ν (rotated H M) - Q) ≤ second ν (signedSquares H c b - Q) := by
  classical
  obtain ⟨M,hm⟩ := square_exact h hq hp
  have hr := h.rotated M
  have hs := Classical.choice hr.finite_atoms
  let D := centeredSquares ν (rotated H M) - Q
  have hd : MemLp D 2 ν := hs.lp.sub hq
  have h0 : (∫ ω, D ω ∂ν) = 0 := by
    unfold D
    simp only [Pi.sub_apply]
    rw [integral_sub (hs.lp.integrable (by norm_num)) (hq.integrable (by norm_num)),hs.zero,hz,sub_self]
  refine ⟨M,fun c b => error_le hs.lp (h.signed_lp c b) hq
    (signed_cross h hd h0 ?_ _ _) ?_⟩
  · intro i
    simpa [linear,Pi.single_apply,D] using hm (Pi.single i 1)
  have he : centeredSquares ν (rotated H M) =
      signedSquares (rotated H M) (fun _ => 1) (∫ ω, squareSum (rotated H M) ω ∂ν) := by
    funext ω
    simp [centeredSquares,squareSum,signedSquares]
  change (∫ ω, D ω * centeredSquares ν (rotated H M) ω ∂ν) = 0
  rw [he]
  exact signed_cross hr hd h0 (fun i => hm (fun j => M j i)) _ _

end Subthree.Frob.Loeb
