import Subthree.BulkBaseline

/-! Subtract the constant term from the cosine test using the scalar baseline estimate. -/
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

def cost (p δ c h D B C : ℝ) :=
  3*(Pietsch.price p δ c h * D) + 2*(Signs.jointCost p δ c * (D + B * bill h C))

theorem cost_bound (hp : Weighted.Input μ ν L n r p δ c) (hs : Ent.Density σ μ h)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) D) (hd : 0 ≤ D) (hm : ν.mean g ≤ M)
    (hu : ∀ i, ‖u i‖ ≤ C) (hq : ∀ y, ‖q y‖ ≤ 1) :
    -(cost p δ c h D M C) ≤
      ν.mean (fun y => g y * σ.mean (fun i => L i y * (1 - cos ⟪u i,q y⟫))) := by
  have hh := baseline hp.tests hs hg hd
  have hc := cosine (Ent.from_input hp) hs hg hd hu hq
  have ht := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hm
    (bill_nonneg hs.nn C)) D) (Ent.from_input hp).pos.le
  have e (i y) : L i y * (1 - cos ⟪u i,q y⟫) =
      3*L i y - 2*(L i y * (1+cos ⟪u i,q y⟫/2)) := by ring
  simp only [e,Weights.mean_sub,Weights.mean_scale σ,mul_sub,mul_left_comm (g _) 3,
    mul_left_comm (g _) 2,Weights.mean_scale ν]
  unfold cost Signs.jointCost
  linarith only [(abs_le.mp hh).1,hc,ht]


end Bulk

end Subthree
