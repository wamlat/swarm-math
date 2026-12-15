import Subthree.Estimates

/-! Finite probability kernels and adjoints. The estimates use the
squared operator norm, so that the constants in the second variation
can be used directly. Vanishing weights are allowed. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology

namespace Weighted
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {μ : Weights W} {ν : Weights V} {ρ : Weights U}
  {L : W → V → ℝ} {M : V → U → ℝ} {b d s : ℝ}

def energy (μ : Weights W) (f : W → ℝ) := μ.mean (fun i => (f i)^2)

def Op (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (b : ℝ) :=
  ∀ f, energy μ (action ν L f) ≤ b * energy ν f

def flip (L : W → V → ℝ) (y : V) (i : W) := L i y

def comp (ν : Weights V) (L : W → V → ℝ) (M : V → U → ℝ) (i : W) (j : U) :=
  ν.mean (fun y => L i y * M y j)

lemma energy_nn (μ : Weights W) (f : W → ℝ) : 0 ≤ energy μ f :=
  μ.mean_nonneg fun _ => sq_nonneg _

lemma energy_mul (μ : Weights W) (r : ℝ) (f : W → ℝ) :
    energy μ (fun i => r * f i) = r^2 * energy μ f := by
  simp only [energy,mul_pow,Weights.mean_scale]

theorem dual (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (f : W → ℝ) (g : V → ℝ) :
    μ.mean (fun i => f i * action ν L g i) =
      ν.mean (fun y => action μ (flip L) f y * g y) := by
  simp only [action,flip,← Weights.mean_scale,← Weights.mean_right]
  rw [μ.mean_comm ν (fun i y => f i * (L i y * g y))]
  simp only [mul_left_comm (f _) (L _ _),mul_assoc]

omit [Fintype W] in
theorem action_comp (ν : Weights V) (ρ : Weights U) (L : W → V → ℝ)
    (M : V → U → ℝ) (g : U → ℝ) :
    action ρ (comp ν L M) g = action ν L (action ρ M g) := by
  funext i
  simp only [action,comp,← Weights.mean_right,← Weights.mean_scale,mul_assoc]
  exact ρ.mean_comm ν (fun j y => L i y * (M y j * g j))

theorem Op.trans (h : Op μ ν L b) (hb : 0 ≤ b) (k : Op ν ρ M d) :
    Op μ ρ (comp ν L M) (b*d) := by
  intro g
  rw [action_comp,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (k g) hb)

theorem Op.adj (h : Op μ ν L b) (hb : 0 < b) : Op ν μ (flip L) b := by
  intro f
  let g := action μ (flip L) f
  have hfg : μ.mean (fun i => f i * action ν L g i) = energy ν g := by
    rw [dual]; simp only [energy,g,pow_two]
  have he := energy_nn μ (fun i => b*f i - action ν L g i)
  have hh (i : W) : (b*f i - action ν L g i)^2 =
      b^2 * (f i)^2 - (2*b) * (f i * action ν L g i) + (action ν L g i)^2 := by ring
  simp only [energy,hh,Weights.mean_add,Weights.mean_sub,Weights.mean_scale,hfg] at he
  change energy ν g ≤ b * energy μ f
  apply le_of_mul_le_mul_left _ hb
  change 0 ≤ b^2 * energy μ f - (2*b) * energy ν g + energy μ (action ν L g) at he
  linarith only [he,h g]

theorem Op.smul (h : Op μ ν L b) (r : ℝ) : Op μ ν (fun i j => r*L i j) (r^2*b) := by
  intro f
  have he : action ν (fun i j => r*L i j) f = fun i => r*action ν L f i := by
    funext i
    simp only [action,mul_assoc,Weights.mean_scale]
  rw [he,energy_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f) (sq_nonneg _)

theorem Op.weaken (h : Op μ ν L b) (hbd : b ≤ d) : Op μ ν L d :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right hbd (energy_nn _ _))


/-- Positivity tested against every real function on the weighted space. -/
def Positive (μ : Weights W) (X : W → W → ℝ) : Prop :=
  ∀ f, 0 ≤ μ.mean (fun i => f i * action μ X f i)

def gram (ν : Weights V) (L : W → V → ℝ) (s : ℝ) (i j : W) :=
  s⁻¹ * comp ν L (flip L) i j

omit [Fintype W] in
theorem gram_eq (ν : Weights V) (L : W → V → ℝ) (s : ℝ) (i j : W) :
    gram ν L s i j = ν.mean (fun y => L i y * L j y) / s := by
  rw [gram,inv_mul_eq_div]; rfl

omit [Fintype W] in
theorem gram_symm (ν : Weights V) (L : W → V → ℝ) (s : ℝ) (i j : W) :
    gram ν L s i j = gram ν L s j i := by
  simp only [gram_eq,mul_comm (L i _)]

theorem gram_test (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (s : ℝ) (f : W → ℝ) :
    μ.mean (fun i => f i * action μ (gram ν L s) f i) =
      s⁻¹ * energy ν (action μ (flip L) f) := by
  have he : action μ (gram ν L s) f =
      fun i => s⁻¹ * action ν L (action μ (flip L) f) i := by
    rw [← action_comp]
    funext i
    simp only [action,gram,mul_assoc,Weights.mean_scale]
  simp only [he,mul_left_comm (f _) s⁻¹,Weights.mean_scale]
  rw [dual]; simp only [energy,pow_two]

theorem gram_positive (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (hs : 0 < s) :
    Positive μ (gram ν L s) := by
  intro f
  rw [gram_test]
  exact mul_nonneg (inv_pos.mpr hs).le (energy_nn _ _)

theorem Op.gram_bound (h : Op μ ν L b) (hb : 0 < b) (s : ℝ) :
    Op μ μ (gram ν L s) ((b/s)^2) := by
  rw [div_pow,div_eq_inv_mul,← inv_pow,pow_two b]
  exact (h.trans hb.le (h.adj hb)).smul _

omit [Fintype W] in
theorem gram_diag (ν : Weights V) (hs : 0 < s) {a : ℝ} (h : ∀ i y, |L i y| ≤ a) (i : W) :
    gram ν L s i i ≤ a^2 / s := by
  rw [gram_eq]
  apply div_le_div_of_nonneg_right _ hs.le
  apply ν.mean_le
  intro y
  rw [← pow_two]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i y) 2

end Weighted
end Subthree
