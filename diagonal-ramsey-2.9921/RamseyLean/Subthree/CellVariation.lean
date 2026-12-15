import Subthree.CellPredictor

/-! Any Lipschitz function of a cell average changes by at most a constant times the square root of the energy increment. -/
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

def Stable (h : HasMoments μ x) (F : Event W → G) (c : ℝ) :=
  ∀ E D, ‖F E - F D‖ ≤ c * ‖average h E - average h D‖

omit [InnerProductSpace ℝ G] in
lemma Stable.change (hs : Stable h F c) (ht : ∀ i w, t (Q.tag i w) = P.tag i w) :
    (Q.law μ).mean (fun d => ‖F (Q.event d) - F (P.event (t d))‖^2) ≤
      c^2 * (Q.energy h - P.energy h) := by
  rw [← gain h ht,← Weights.mean_scale]
  apply (Q.law μ).mean_mono
  intro d
  rw [norm_sub_rev,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hs _ _) _

theorem Stable.difference (hs : Stable h F c) (hr : Q.Finer P)
    {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ M) :
    ‖Q.predict μ F f - P.predict μ F f‖^2 ≤
      M^2 * (c^2 * (Q.energy h - P.energy h)) := by
  obtain ⟨t,ht⟩ := hr
  rw [predict_difference μ ht]
  apply (predict_cs (Q.law μ).nonneg (Q.integral_bound μ hf) _).trans
  rw [(Q.law μ).total,one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.change ht) (sq_nonneg M))
  rw [← Weights.mean_scale]
  exact le_rfl


end Level

end Cells

end Subthree.Frob
