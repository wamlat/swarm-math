import Subthree.CutSchedule

/-! Keep separate tolerances for singleton and internal tests. Only the singleton allowance determines the first operator cap. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

def scale (j : ℕ) (ε : ℝ) := (2:ℝ)^j * ε

def cap (a : ℝ) : ℕ → ℝ
  | 0 => a
  | j+1 => nextCost a (cap a j)

lemma cap_ge (ha : 0 < a) (j : ℕ) : a ≤ cap a j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (next_ge ha (ha.le.trans ih))

lemma scale_succ (j : ℕ) (ε : ℝ) : scale (j+1) ε = scale j ε + scale j ε := by
  rw [scale,scale,pow_succ]
  ring

structure Ready (x m : Vec (A → I)) (n H₀ a δ ε : ℝ) : Prop where
  power : 0 < n
  size : 0 < H₀
  cutoff : H₀ ≤ a
  first : 0 ≤ δ
  rest : 0 ≤ ε
  tensor : ‖x‖ ≤ H₀*n
  moment : ‖m‖ ≤ H₀
  singleton : ∀ S ∈ targets A, S.card = 1 → Small S m (H₀*n/a) δ
  internal : ∀ S ∈ targets A, 2 ≤ S.card → Small S x n (ε*n)

structure Stage (x m y : Vec (A → I)) (n H₀ a δ ε : ℝ)
    (R₀ : Finset (Finset A)) (j : ℕ) : Prop where
  length : ‖y‖ ≤ H₀*n
  bound : ∀ T ∈ R₀, Op (cut T y) (cap a j)
  small : ∀ T ∈ targets A, 2 ≤ T.card → Small T y n (scale j ε*n)
  loss : |⟪x-y,m⟫| ≤ scale j (δ+ε)*(H₀*n)

lemma Ready.start (h : Ready x m n H₀ a δ ε) : Stage x m x n H₀ a δ ε ∅ 0 := by
  refine ⟨h.tensor,fun T hT => by simp at hT,?_,?_⟩
  · simpa only [scale,pow_zero,one_mul] using h.internal
  rw [sub_self,inner_zero_left,abs_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg h.first h.rest))
    (mul_pos h.size h.power).le

end Trim

end Residual

end Subthree.Frob
