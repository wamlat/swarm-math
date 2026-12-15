import Subthree.BulkQuadratic

/-! The quadratic penalty tends to zero even after multiplication by any fixed power of the logarithm. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

lemma bill_rate {H : ℕ → ℝ} (hh : Slow H) (C K : ℝ) :
    Rapid (fun n => (K+1)*eps n ^ 4 * bill (H n) ((eps n)⁻¹*C)) := by
  have hb : Slow (fun n => bill (H n) 0) :=
    ((Slow.constant _).add ((Slow.constant _).mul hh)).add (Slow.constant _)
  have h₄ := eps_rapid hb (by decide : 0 < 4)
  have h₂ := eps_rapid (Slow.constant (8*C^2)) (by decide : 0 < 2)
  apply ((h₄.add h₂).const (K+1)).congr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := eps_pos hn
  unfold bill
  field_simp
  ring

theorem total_rapid {H : ℕ → ℝ} (hh : Slow H) (p δ c a C K : ℝ) :
    Rapid (fun n => total p δ c (H n) a C K (eps n)) := by
  have ht := (Slow.constant (log a⁻¹)).add hh
  have hp := Pietsch.price_slow ht p δ c
  have he : Rapid (fun n => eps n ^ 2) := (eps_degree _).rapid (by norm_num)
  have hr : Rapid (fun n => Pietsch.price p δ c (log a⁻¹+H n) * (eps n^2*(C^2+1))) := by
    simp only [← mul_assoc]
    exact (eps_rapid hp (by decide : 0 < 2)).right _
  have hw := (he.right (C^2+1)).add (bill_rate ht C K)
  exact (((hr.const 3).add ((hw.const (Signs.jointCost p δ c)).const 2)).const 2).add
    ((he.const (5*K)).const (2/c))


end Bulk

end Subthree
