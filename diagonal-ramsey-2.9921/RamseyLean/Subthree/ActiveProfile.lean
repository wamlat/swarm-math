import Subthree.ActiveBlock

/-! Realize an active rule in a frame of the original dimension. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame
namespace Box
variable {m n : ℕ} {d t : ℝ}


namespace Active
variable (s : Finset (Fin n)) (G : Frame n) (r : TestRule s.card)

theorem cross (hd : 0 < d) (hm : (∫ x, r.K x ∂stdLaw (Fin s.card)) = d)
    (c v : ℝ) (a : Fin n → ℝ) :
    Integrable (fun w => H s G r w * G.score c v a w) G.μ ∧
      (∫ w, H s G r w * G.score c v a w ∂G.μ) =
        d * (c + v*0 + ∑ i, a i * pad s (pick d r) i) := by
  let B := fun i w => a i * (H s G r w * G.U i w)
  have hB (i) : Integrable (B i) G.μ := (mul_U s G r i).const_mul _
  have hl : Integrable (fun w => c*H s G r w + v*(H s G r w * G.Z w)) G.μ :=
    ((finite s G r).const_mul _).add ((mul_Z s G r).const_mul _)
  have he (w : G.Ω) : H s G r w * G.score c v a w =
      c*H s G r w + v*(H s G r w * G.Z w) + ∑ i, B i w := by
    rw [Frame.score,mul_add,mul_add,Finset.mul_sum]
    congr 1
    · ring
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [B,Frame.U]
    ring
  simp_rw [he]
  have hi := integrable_finsetSum Finset.univ (fun i _ => hB i)
  refine ⟨hl.add hi,?_⟩
  rw [integral_add hl hi,integral_add ((finite s G r).const_mul _)
    ((mul_Z s G r).const_mul _),integral_const_mul,integral_const_mul,mass,hm,linear,
    integral_finsetSum _ (fun i _ => hB i)]
  have hv (i) : (∫ w, B i w ∂G.μ) = d*(a i * pad s (pick d r) i) := by
    unfold B
    rw [integral_const_mul,coordinate s G r hd]
    ring
  simp_rw [hv]
  rw [← Finset.mul_sum]
  ring

theorem feasible_pad (hd : 0 < d) (hm : (∫ x, r.K x ∂stdLaw (Fin s.card)) = d)
    (hp : ∀ i, 0 ≤ pick d r i) :
    pad s (pick d r) ∈ feasible n d := by
  let F := standardFrame n
  apply subset_closure
  exact ⟨pad_pos s hp,⟨⟨F,F.moments,H s F r,ae_of_all _ (fun _ => r.bound _),
    ⟨finite s F r,(mass s F r).trans hm⟩,cross s F r hd hm⟩⟩⟩

lemma sum_apply (a : Fin s.card → ℝ) (f : Fin n → ℝ) :
    (∑ j, pad s a j * f j) = ∑ i, a i * take s f i := by
  rw [sum_total s _ (by intro i hi; simp [pad,hi])]
  simp only [pad_embed]
  rfl

lemma take_pad (a : Fin s.card → ℝ) : take s (pad s a) = a :=
  funext fun i => pad_embed s a i

def threshold (C : Ellipsoid s.card) (u : ℝ) := 2*u - ∑ i, C.a i

lemma cutoff_score (C : Ellipsoid s.card) (u : ℝ) (w : G.Ω) :
    G.score (threshold s C u) 0 (pad s C.a) w = 2*(u - C.rad (G.block (embed s) w)) := by
  rw [Frame.score,sum_apply,C.radial,threshold,zero_mul,add_zero]
  simp only [take,Frame.block,embed,mul_sub,mul_one,Finset.sum_sub_distrib]
  ring

end Active
end Box
end Subthree.Regular
