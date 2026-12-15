import Subthree.SliceBounds

/-! Choose an information budget and scaled thresholds that work for all sufficiently large powers. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

variable {T₀ : Matrix (J × K) I ℝ}

variable {κ ζ : ℝ}

structure LowSchedule (H B a C κ ζ M η u N₀ : ℝ) : Prop where
  infoPos : 0 < η
  testPos : 0 < u
  infoBound : ∀ n t : ℝ, N₀ ≤ n → t ≤ η*n*(2*B)^2 →
    H^2*((log C + 2*t)/a) ≤ M*n
  mean : √(κ*M*B^4) ≤ ζ/4
  error : H^2*u ≤ ζ/8

lemma low_schedule (hh : 0 < H) (hb : 0 < B) (ha : 0 < a)
    (hk : 0 < κ) (hz : 0 < ζ) (C : ℝ) :
    ∃ M η u N₀, LowSchedule H B a C κ ζ M η u N₀ := by
  obtain ⟨M,u,hm,hu,ht,hv⟩ := low_tolerances hh hb hk hz
  obtain ⟨η,N₀,he,hi⟩ := information_scale hh hb ha hm C
  exact ⟨M,η,u,N₀,he,hu,hi,ht,hv⟩

variable {N₀ : ℝ}

lemma LowSchedule.forecast (hs : LowSchedule H B a C κ ζ M η u N₀)
    (hx : Prior μ x n d b a C) (hc : 0 < C) (hn : N₀ ≤ n)
    {g : Matrix I I ℝ} (ho : Op g H)
    (t : W → W) (ht : info μ t ≤ η*n*(2*B)^2) :
    μ.mean (fun i => ‖guess μ t (projectRows g x) i‖^2) ≤ M*n :=
  (forecast_image hx hc t ho).trans (hs.infoBound _ _ hn ht)


end Localize

end Residual

end Subthree.Frob
