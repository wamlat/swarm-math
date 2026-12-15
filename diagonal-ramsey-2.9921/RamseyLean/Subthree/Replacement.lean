import Subthree.Peak

/-! The linear normal coordinate can be handled using only second
moment recovery by added quadratic coordinates. This file reduces
the ball inequality to that approximation, the radial integral and
the conditions at the dual maximum. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
namespace Box

def Replacement : Prop :=
  ∀ d ∈ Ioo (0:ℝ) 1, ∀ p : Profile, Selection p d → ∀ ε : ℝ, 0 < ε →
  ∃ m : ℕ, ∃ v : Fin m → ℝ, Fin.append p.θ v ∈ realized (p.n+m) d ∧
    p.b^2 ≤ (∑ i, (v i)^2)/2 + ε

lemma lead {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) : x^2/2 ≤ f x := by
  have hs := series hx hh
  have h := hs.summable.le_tsum 0 (fun _ _ => by positivity)
  rw [hs.tsum_eq] at h
  simpa using h

lemma added {t ε d : ℝ} (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : 0 < ε) (p : Profile) {m : ℕ} {v : Fin m → ℝ}
    (hy : Fin.append p.θ v ∈ realized (p.n+m) d)
    (hb : p.b^2 ≤ (∑ i, (v i)^2)/2 + ε) :
    p.price t ≤ value t (Fin.append p.θ v) + ε := by
  have hc := box _ hd (a := Fin.append p.θ v) (subset_closure hy)
  have hq : (t^2 * ∑ i, (v i)^2)/2 ≤ ∑ i, f (t*v i) := by
    rw [mul_sum,Finset.sum_div]
    apply sum_le_sum
    intro i _
    have h₀ : 0 ≤ v i := by
      simpa only [Pi.zero_apply,Fin.append_right] using hc.1 (Fin.natAdd p.n i)
    have h₁ : v i ≤ 1 := by
      simpa only [Pi.one_apply,Fin.append_right] using hc.2 (Fin.natAdd p.n i)
    rw [← mul_pow]
    exact lead (mul_nonneg ht.1.le h₀) ((mul_le_of_le_one_right ht.1.le h₁).trans_lt ht.2)
  rw [value,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Profile.price]
  have hl := mul_le_of_le_one_left he.le (pow_le_one₀ ht.1.le ht.2.le (n := 2))
  linarith only [hq,he,hl,mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

theorem balls {g : Family} (hr : Radial g) (hc : Necessary) (ha : Replacement) : Balls g := by
  intro d hd t ht p s ε hε
  obtain ⟨n,v,hy,hb⟩ := ha d hd p s ε hε
  obtain ⟨z,hz,hm⟩ := attain hd.1 ht hy
  obtain ⟨m,hm',hk⟩ := peak hr hc hd ht hz
  exact ⟨m,hm',(added hd.1 ht hε p hy hb).trans (add_le_add_left (hm.trans hk) _)⟩

end Box
end Subthree.Regular
