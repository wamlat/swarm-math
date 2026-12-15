import Subthree.ListRuns

/-! The chosen observations obey all fixed-accuracy Gram estimates
simultaneously. The predicted factors have vanishing normalized energy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Lists.Observation
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)]
  {R : Lists W L n}

variable (Z : Observation R)

omit [∀ i, DecidableEq (L i)] in
theorem small (hn : Tendsto n U atTop) : Small n Z.prediction := by
  have h := ((Rates.length_limit R.k R.C Z.slow).div_nat.zero).comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun i => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [R.valid,Z.accurate,Z.size_le] with i hi ha hb
  exact div_le_div_of_nonneg_right (predicted_norm hi ha hb) (Nat.cast_nonneg _)

theorem approximable (hn : Tendsto n U atTop) : Approximable n (gram Z.remainder) := by
  intro ε he
  obtain ⟨δ,hd,hu,h⟩ := Mixed.fixed_accuracy R.k R.C Z.slow (pow_pos he 2)
  have hp := mul_pos (rates R.constant R.constant).2.2.2.2 (zero_lt_one.trans_le (one_ell hd hu))
  refine ⟨_,hp.le,?_⟩
  filter_upwards [R.valid,Z.accurate,Z.size_le,hn.eventually h] with i hi ha hb hf
  obtain ⟨F,hF,hE⟩ := hf hi ha hb
  exact row_cut hi.power he hp.le (hF.schur hp.le) hE

variable [∀ i, DecidableEq (V i)] {S : Lists V L n} (Y : Observation S)

def difference (i : ℕ) : Mats W V i :=
  product R.matrix S.matrix i - product Z.remainder Y.remainder i -
    product Z.prediction Y.prediction i

theorem error_rate :
    ∃ b : ℕ → ℝ, Rates.Rapid b ∧ ∀ᶠ i in U, ‖Z.difference Y i‖^2 ≤ b (n i) := by
  refine ⟨_,Mixed.double_rate R.k S.k R.C S.C Z.slow Y.slow,?_⟩
  filter_upwards [R.valid,S.valid,Z.accurate,Y.accurate,Z.size_le,Y.size_le]
    with i hi hj hz hy hr hs
  exact error_bound hi hj hz hy hr hs

theorem error_limit (hn : Tendsto n U atTop) :
    Tendsto (fun i => ‖Z.difference Y i‖) U (𝓝 0) := by
  obtain ⟨b,hb,h⟩ := Z.error_rate Y
  have he : Tendsto (fun i => ‖Z.difference Y i‖^2) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hb.zero.comp hn)
      (Eventually.of_forall fun _ => sq_nonneg _) h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

end Lists.Observation
end Subthree.Frob
