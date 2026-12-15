import Subthree.ActiveProfile

/-! At a dual maximum the lower cutoff beats every rule on the
active coordinates, even if the original moment vector was attained
only in the closure. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame
namespace Box
variable {m n : ℕ} {d t : ℝ}


namespace Active
variable (s : Finset (Fin n)) (C : Ellipsoid s.card)

def cut (u : ℝ) : TestRule s.card := ⟨C.lower u,C.lower_meas u,C.lower_range u⟩

lemma compare (u : ℝ) (hd : 0 < d) (hm : C.mass u = d) {y : Fin n → ℝ}
    (hy : y ∈ realized n d) :
    ∑ i, C.a i * take s y i ≤ ∑ i, C.a i * pick d (cut s C u) i := by
  obtain ⟨_,⟨R⟩⟩ := hy
  let a := pad s C.a
  let c := threshold s C u
  let G := R.G
  have hj := R.cross c 0 a
  have hk := cross s G (cut s C u) hd hm c 0 a
  have h : (∫ w, R.H w * G.score c 0 a w ∂G.μ) ≤
      ∫ w, H s G (cut s C u) w * G.score c 0 a w ∂G.μ := by
    apply integral_mono_ae hj.1 hk.1
    filter_upwards [R.range] with w hw
    unfold c a
    rw [cutoff_score]
    let z := C.rad (G.block (embed s) w)
    change R.H w * (2*(u-z)) ≤ Ellipsoid.step u z * (2*(u-z))
    unfold Ellipsoid.step
    split
    · exact mul_le_mul_of_nonneg_right hw.2 (by linarith)
    exact mul_le_mul_of_nonpos_right hw.1 (by linarith)
  rw [hj.2,hk.2] at h
  change d * (c + 0*0 + ∑ i, pad s C.a i * y i) ≤
     d * (c + 0*0 + ∑ i, pad s C.a i * pad s (pick d (cut s C u)) i) at h
  rw [sum_apply,sum_apply,take_pad] at h
  exact le_of_add_le_add_left ((mul_le_mul_iff_right₀ hd).mp h)

lemma closed (u : ℝ) (hd : 0 < d) (hm : C.mass u = d) {y : Fin n → ℝ}
    (hy : y ∈ feasible n d) :
    ∑ i, C.a i * take s y i ≤ ∑ i, C.a i * pick d (cut s C u) i := by
  let z := ∑ i, C.a i * pick d (cut s C u) i
  have hs : feasible n d ⊆ {x | ∑ i, C.a i * take s x i ≤ z} := by
    apply closure_minimal (fun _ hx => compare s C u hd hm hx)
    have hc : Continuous (fun x : Fin n → ℝ => ∑ i, C.a i * take s x i) := by
      unfold take
      fun_prop
    exact isClosed_le hc (continuous_const (y := z))
  exact hs hy

lemma dual_le {x y a : Fin m → ℝ}
    (he : ∑ i, a i * x i ≤ ∑ i, a i * y i) :
    dual t x a ≤ dual t y a := by
  have h (b : Fin m → ℝ) : dual t b a =
      (t^2 * ∑ i, a i*b i - ∑ i, t*a i + ∑ i, log (1+t*a i))/2 := by
    simp only [dual,offer,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.mul_sum]
  rw [h,h]
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  linarith only [hh]

end Active
end Box

namespace Ellipsoid.Shell
open Box
variable {m : ℕ} {C : Ellipsoid m} (S : Shell C) {d : ℝ}

def rule : TestRule m := ⟨C.lower S.r,C.lower_meas _,C.lower_range _⟩

def Optimal (d : ℝ) : Prop :=
  0 < d ∧ C.mass S.r = d ∧
    ∀ r : TestRule m, (∫ x, r.K x ∂stdLaw (Fin m)) = d →
      (∀ i, 0 ≤ pick d r i) → ∀ b : Fin m → ℝ, (∀ i, 0 ≤ b i) →
        dual S.t (pick d r) b ≤ dual S.t (pick d S.rule) C.a

end Ellipsoid.Shell
end Subthree.Regular
