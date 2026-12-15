import Subthree.ResponseAccuracy

/-! Finite quadratic transfer with constants uniform over the dimensions, spaces, entries and regular arrays. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

variable {p D H a : ℝ}

theorem transfer (D : ℝ) (hp : 0 < p) (ha : 0 < a) (hH : 1 ≤ H)
    (hb : 0 ≤ B) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ (l : ℕ) (C t : ℝ), 0 < t ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype V]
        {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {r A : ℝ} {k : ℕ} {y : V → Vec I},
        0 < r → r ≤ D*m → Weighted.ExpRows μ (Weighted.gram ν R r) a H →
        Weighted.Op μ ν R p → Fit ν y m A B → Occupies y m k →
        Near ν (Weighted.flip R) μ y c (t^2) →
        Approximates μ (answer ν (Weighted.flip R) y) m k l C ε := by
  obtain ⟨h,l,t,hh,hl,ht,herr⟩ := term_accuracy c he
  obtain ⟨η,hη,hu⟩ := energy_accuracy p D H a B c ht
  refine ⟨l,constant η (√c),t,ht,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hu,eventually_gt_atTop 0]
    with m hm hn I W V _ _ _ _ _ μ ν R r A k y hr hD htail hop hy hs hnear
  obtain ⟨T,hT⟩ := cap_exists hs hnear
  refine approximation hc ht hh hl hn hη hT (fun z hz => ?_) herr
  apply (energy_bound htail hop hp ha (zero_lt_one.trans_le hH) hr hy z).trans
  apply le_trans _ hm
  have h₀ := log_nonneg hH
  have h₁ := info_nn μ z
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hD
    (div_le_div_of_nonneg_right (add_le_add_right hz _) ha.le)
    (by positivity) (hr.le.trans hD)) hp.le) (by positivity)


end Partition

end Quad
end Subthree.Frob
