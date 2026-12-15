import Subthree.PivotEntropyIdentity

/-! The two entropy interaction errors reduce to tests against the other independent factor. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

open Ent

def interaction (μ : Weights W) (ν : Weights V) (ρ : Weights I) (F : W → V → ℝ)
    (G : I → V → ℝ) :=
  ρ.mean fun u => Weighted.energy μ
    (Ent.action ν (fun w y => F w y - 1) (fun y => xlog (G u y)))

lemma entropy_step (μ : Weights W) (ν : Weights V) (f : Fin (k+1) → W → V → ℝ) :
    Weighted.energy (draws (k+1) μ) (remainder ν f) ≤
      3*(interaction μ ν (draws k μ) (f 0) (product fun a => f a.succ) +
        interaction (draws k μ) ν μ (product fun a => f a.succ) (f 0) +
        Weighted.energy (draws k μ) (remainder ν (fun a => f a.succ))) := by
  let g := fun a : Fin k => f a.succ
  let A := fun b w => Ent.action ν (fun i y => f 0 i y - 1)
    (fun y => xlog (product g b y)) w
  let D := fun b w => Ent.action ν (fun u y => product g u y - 1)
    (fun y => xlog (f 0 w y)) b
  let H := remainder ν g
  have he := (draws k μ).mean_mono fun b => μ.mean_mono fun w =>
    three_square (A b w) (D b w) (H b)
  simp only [Weights.mean_scale,Weights.mean_add,Weights.mean_const] at he
  rw [Weights.mean_comm (draws k μ) μ (fun b w => D b w ^ 2)] at he
  rw [Weighted.energy,Coupling.draws_cons_mean]
  simp_rw [remainder_cons]
  exact he


end Pivot

end Residual

end Subthree.Frob
