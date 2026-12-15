import Subthree.WitnessCompression

/-! One exponential bound applies to both parts of a partition of the pivot weights, with no lower bound on their masses. -/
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

def part (ρ : Weights W) (X : W → V → ℝ) (f : W → ℝ) (y : V) :=
  ρ.mean fun i => f i * X i y

def Cap (ν : Weights V) (g : V → ℝ) (n C a : ℝ) :=
  Ent.Upper ν (fun y => n*g y) C a

lemma part_cap (hp : Ent.Restricted μ ν L p δ c) (hd : Ent.Density ρ μ h) (hn : 0 < n)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) {w : W → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hx : ∀ i y, X i y = w i * L i y / n) :
    Cap ν (part ρ X f) n (Ent.scale p δ c) (Ent.logBound p δ h) := by
  have hm (i : W) : f i * w i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hf i).1 (hw i).1,(mul_le_of_le_one_right (hf i).1 (hw i).2).trans (hf i).2⟩
  have he : (fun y => n*part ρ X f y) = Ent.adjoint ρ L (fun i => f i * w i) := by
    funext y
    rw [part,← Weights.mean_scale,Ent.adjoint]
    exact Ent.eq_mean _ fun i _ => by rw [hx]; field_simp
  rw [Cap,he]
  exact hp.upper hd hm

def excess (n C a : ℝ) (g : V → ℝ) (y : V) := exp (n*g y/C-a)

lemma Cap.unit (hg : Cap ν g n C a) :
    ν.mean (excess n C a g) ≤ 1 := by
  unfold excess
  simp only [Real.exp_sub,div_eq_mul_inv,Weights.mean_right]
  rw [← div_eq_mul_inv,div_le_one (exp_pos _)]
  simpa only [div_eq_mul_inv] using hg.exp

omit [Fintype V] in
lemma large_excess (hn : 0 < n) (hc : 0 < C) (ht : a+log D ≤ n*t/C)
    {y : V} (hy : t < g y) : D ≤ excess n C a g y := by
  rcases le_or_gt D 0 with hd|hd
  · exact hd.trans (exp_pos _).le
  apply (Real.log_le_iff_le_exp hd).mp
  exact le_sub_iff_add_le'.mpr (ht.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.le hn.le) hc.le))


end Bulk

end Subthree
