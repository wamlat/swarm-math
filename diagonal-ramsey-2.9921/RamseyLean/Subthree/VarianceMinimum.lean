import Subthree.VarianceMove

/-! All occupied scales yield the same value of the first variation.
Four distinct scales are impossible. The resulting spare coordinate
makes the minimum global on the whole scale interval. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {r : Range} {n : ℕ} {p : ArrayV n} {c : ℝ} {T : ℝ → ℝ}

lemma present_pos (h : p ∈ allowed r n) (hc : Present p c) : 0 < mass p := by
  obtain ⟨i,hi,_⟩ := hc
  exact hi.trans_le (weight_le h i)

namespace Stationary

lemma equal (hs : Stationary r p T) (h : p ∈ allowed r n) (hc : Present p c) :
    mass p * T c = act p T := by
  let d (i : Fin n) := p.1 i*(mass p*T (p.2 i)-act p T)
  have hd (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ d i :=
    mul_nonneg (h.1 i) (sub_nonneg.mpr (hs _ (h.2.1 i) (slot_at h i) _ h.2.2))
  have he : ∑ i, d i = 0 := by
    simp only [d,mul_sub,sum_sub_distrib]
    rw [← sum_mul,show (∑ i, p.1 i * (mass p * T (p.2 i))) = mass p * act p T from by
      rw [act,mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)]
    exact sub_self _
  obtain ⟨i,hi,rfl⟩ := hc
  have hk := (sum_eq_zero_iff_of_nonneg hd).mp he i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hi.ne')

lemma same (hs : Stationary r p T) (h : p ∈ allowed r n) {d : ℝ}
    (hc : Present p c) (hd : Present p d) : T c = T d :=
  mul_left_cancel₀ (present_pos h hc).ne' ((hs.equal h hc).trans (hs.equal h hd).symm)

theorem free (hs : Stationary r p T) (h : p ∈ allowed r n) (s : Shape T r.C)
    (hn : 4 ≤ n) (hc : c ∈ Icc 0 r.C) : Slot r p c := by
  classical
  by_contra bad
  have hp (i : Fin n) : 0 < p.1 i :=
    lt_of_le_of_ne (h.1 i) (fun e => bad (slot_empty h e.symm hc))
  have hi : Function.Injective p.2 := by
    intro i j he
    by_contra hj
    exact bad (slot_double h hj he hc)
  let A := Finset.univ.image p.2
  have ha : 4 ≤ A.card := by
    simpa only [A,card_image_of_injective _ hi,card_univ,Fintype.card_fin] using hn
  let x := A.orderEmbOfCardLe ha
  have hx (a : Fin 4) : Present p (x a) := by
    obtain ⟨i,_,he⟩ := mem_image.mp (A.orderEmbOfCardLe_mem ha a)
    exact ⟨i,hp i,he⟩
  exact s.no_four (present_range h (hx 0)).1 (present_range h (hx 3)).2
    (x.strictMono (show (0:Fin 4) < 1 by decide))
    (x.strictMono (show (1:Fin 4) < 2 by decide))
    (x.strictMono (show (2:Fin 4) < 3 by decide))
    (hs.same h (hx 0) (hx 1)) (hs.same h (hx 1) (hx 2)) (hs.same h (hx 2) (hx 3))

theorem minimum (hs : Stationary r p T) (h : p ∈ allowed r n) (s : Shape T r.C)
    (hn : 4 ≤ n) (hc : Present p c) : IsMinOn T (Icc 0 r.C) c := by
  intro x hx
  apply (mul_le_mul_iff_right₀ (present_pos h hc)).mp
  rw [hs.equal h hc]
  exact hs _ hx (hs.free h s hn hx) _ h.2.2

end Stationary

end Subthree.Marginal.Extreme
