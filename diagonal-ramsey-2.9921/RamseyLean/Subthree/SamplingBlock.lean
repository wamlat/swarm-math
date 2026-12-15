import Subthree.SamplingPair

/-! Partition draws into equal blocks. The product of their averages is an average over the two slots. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

def uniform (hm : 0 < m) : Weights (Fin m) where
  mass _ := (m:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (by positivity : (m:ℝ) ≠ 0)]

lemma uniform_formula (hm : 0 < m) (f : Fin m → ℝ) :
    (uniform hm).mean f = (∑ x, f x) / m := by
  simp only [Weights.mean,uniform,← mul_sum,div_eq_inv_mul]

def index (r : Fin k) (a : Fin m) : Fin (k*m) :=
  finProdFinEquiv (r,a)

lemma distinct {r s : Fin k} (h : r ≠ s) (a b : Fin m) : index r a ≠ index s b :=
  fun he => h (congrArg Prod.fst (finProdFinEquiv.injective he))

lemma injective (r : Fin k) : Function.Injective (index (m := m) r) :=
  fun _ _ he => congrArg Prod.snd (finProdFinEquiv.injective he)

def block (ω : Weights (Fin m)) (r : Fin k) (v : Fin (k*m) → V) (f : V → ℝ) :=
  ω.mean fun a => f (v (index r a))

def twoBlocks (ω : Weights (Fin m)) (r s : Fin k) (v : Fin (k*m) → V)
    (F : V → V → ℝ) :=
  ω.mean fun a => ω.mean fun b => F (v (index r a)) (v (index s b))

omit [Fintype V] in
lemma two_blocks_mul (ω : Weights (Fin m)) (r s : Fin k) (v : Fin (k*m) → V)
    (f g : V → ℝ) :
    twoBlocks ω r s v (fun x y => f x*g y) = block ω r v f * block ω s v g := by
  simp only [twoBlocks,block,Weights.mean_scale,Weights.mean_right]


end Sampling

end Subthree
