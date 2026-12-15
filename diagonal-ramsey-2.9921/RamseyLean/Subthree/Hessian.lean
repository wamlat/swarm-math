import Subthree.Curvature
import Subthree.Support

/-! The two derivative identities of §4 in operator form. Probability
mass zero is harmless since the first identity is multiplied by ν(y). -/
noncomputable section
namespace Subthree.Variation
open Overlaps Real Filter Topology Finset
open Overlaps.Cert (Arm)

variable {V : Type} [Fintype V] {p r ξ D : ℝ} {n : ℕ}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ}
  (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
  (hx : 0 < ξ) (he : r*(1+ξ) = n)

include st hn hD hx he

theorem curvature (f : V → ℝ) (hf : A.ν.mean f = 0) :
    ((n:ℝ)-1)*variance μ (response A f) ≤
      ξ*variance (A.ν.escort (1+ξ)) f := by
  let ζ := A.ν.escort (1+ξ)
  let b := response A f
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hp' : 0 < 1+ξ := by positivity
  have hloc : IsLocalMax (fun t => normPath μ n b t - normPath ζ (1+ξ) f t) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), normPath μ n b t - normPath ζ (1+ξ) f t ≤
      normPath μ n b 0 - normPath ζ (1+ξ) f 0
    filter_upwards [nearby f,nearby b] with t h1 h2
    have ha : A.ν.mean (fun i => 1+t*f i) = 1 := by
      rw [Weights.mean_add,Weights.mean_const,Weights.mean_scale,hf,mul_zero,add_zero]
    have h := (rows_minor st hn hD (fun y => (h1 y).le) ha).trans
      (rows_upper st hn hD hx he _ ha)
    have e : (fun i => (max (1+t*response A f i) 0)^n) = fun i => (1+t*b i)^(n:ℝ) := by
      funext i
      rw [Real.rpow_natCast]
      exact congrArg (fun z : ℝ => z^n) (max_eq_left (h2 i).le)
    rw [e] at h
    have hz (ν : Weights V) (q : ℝ) (g : V → ℝ) : normPath ν q g 0 = 1 :=
      by simp [normPath,Weights.mean_const]
    rw [hz,hz,sub_self]
    exact sub_nonpos.mpr h
  have hh := second_local
    (g := fun t => pathPrime μ n b t - pathPrime ζ (1+ξ) f t)
    (by filter_upwards [path_deriv μ n b,path_deriv ζ (1+ξ) f] with t h₁ h₂ using h₁.sub h₂)
    ((path_second μ n b hp).sub (path_second ζ (1+ξ) f hp')) hloc
  simpa only [add_sub_cancel_left,sub_nonpos] using hh

theorem column_identity (y : V) :
    A.ν.mass y * μ.mean (fun i => Matrix.L A n i y) =
      n * ((A.ν.escort (1+ξ)).mass y - A.ν.mass y) := by
  classical
  let f := fun z => (if z = y then 1 else 0 : ℝ) - A.ν.mass y
  have hm (ν : Weights V) : ν.mean f = ν.mass y - A.ν.mass y := by
    unfold f
    rw [Weights.mean_sub,Weights.mean_const]
    simp [Weights.mean]
  have hb := balance st hn hD hx he f (by rw [hm,sub_self])
  rw [hm] at hb
  rw [← hb,← Weights.mean_scale,← Weights.mean_scale]
  apply congrArg μ.mean
  funext i
  unfold response Matrix.L f
  simp only [mul_sub, sum_sub_distrib, ← sum_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,↓reduceIte]
  unfold Weights.mean
  ring

end Subthree.Variation
