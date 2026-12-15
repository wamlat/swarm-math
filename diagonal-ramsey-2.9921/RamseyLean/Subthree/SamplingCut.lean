import Subthree.SamplingPrepend

/-! Restrict the next draw to vertices that leave enough mass in the required color. Charge each restriction once. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

open Averaging ES
variable [DecidableEq V] {C : Colour V} {j : Bool} {S : Finset V}

lemma cut_mem (hs : 0 < mass μ S) {x : V} (hx : 0 < (cutLaw μ S).mass x) :
    x ∈ S := by
  have h := mul_pos hx hs
  rw [cut_point] at h
  by_contra hn
  simp [hn] at h

lemma next_law (hd : 0 < d) (hh : d ≤ 1/2) (hm : mass μ (small C j μ d) ≤ 1/2) :
    ∃ θ : Weights V, Ent.Density θ μ (log d⁻¹) ∧
      ∀ x, 0 < θ.mass x → d ≤ mass μ (C.cut univ j x) := by
  let S := small C j μ d
  have hs : d ≤ mass μ Sᶜ := by
    rw [mass_mean]
    apply hh.trans
    simpa only using (half_mean hm (a := 1) (f := fun x => if x ∈ Sᶜ then 1 else 0)
      (fun _ => by split <;> norm_num) (fun x hx => by simp [S,hx]) zero_le_one)
  refine ⟨_,density_cut hs hd,?_⟩
  intro x hx
  have hn := mem_compl.mp (cut_mem (hd.trans_le hs) hx)
  rw [← degree_cut]
  exact le_of_not_ge fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma cut_atoms (hd : 0 < d) (hs : d ≤ mass μ S) (ha : ∀ x, μ.mass x ≤ d*a) :
    ∀ x, (cutLaw μ S).mass x ≤ a := by
  intro x
  apply (cut_dominate hs hd x).trans
  exact (mul_le_mul_of_nonneg_left (ha x) (inv_pos.mpr hd).le).trans_eq
    (inv_mul_cancel_left₀ hd.ne' a)


end Sampling

end Subthree
