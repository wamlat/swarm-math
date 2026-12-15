import Subthree.ExpInterpolation

/-! Divided differences of the cumulant at possibly coincident nodes.
A new scale simply adds a factor under the integral. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def node (z : ℂ) (a v : ℝ) := (v:ℂ)*z / den z (v*a)
def product (z : ℂ) (l : List ℝ) (v : ℝ) := (l.map (fun a => node z a v)).prod
def mixed (z : ℂ) (l : List ℝ) := ∫ v in (0:ℝ)..1, z * product z l v
def Scales (l : List ℝ) := ∀ a ∈ l, a ∈ Icc (0:ℝ) 1

variable {z : ℂ} {a b v : ℝ} {l : List ℝ}

lemma Scales.cons (hl : Scales l) (ha : a ∈ Icc (0:ℝ) 1) : Scales (a::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ha
  exact hl x h

lemma empty : Scales [] := by simp [Scales]

lemma node_cont (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    ContinuousOn (node z a) (Icc (0:ℝ) 1) :=
  ContinuousOn.div (by fun_prop) (by unfold den; fun_prop)
    (fun _ hv => Kernel.ne hz (inside hv ha))

lemma node_difference (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    node z a v - node z b v = ((a-b:ℝ):ℂ) * (node z a v * node z b v) := by
  unfold node
  field_simp [Kernel.ne hz (inside hv ha),Kernel.ne hz (inside hv hb)]
  unfold den
  push_cast
  ring

lemma product_cons (z : ℂ) (a : ℝ) (l : List ℝ) (v : ℝ) :
    product z (a::l) v = node z a v * product z l v := by simp [product]

lemma product_cont (hz : z.re ∈ Ico (0:ℝ) 1) (hl : Scales l) :
    ContinuousOn (product z l) (Icc (0:ℝ) 1) := by
  induction l with
  | nil =>
    rw [show product z [] = (fun _ => 1) by funext v; simp [product]]
    exact continuousOn_const
  | cons a l ih =>
    rw [show product z (a::l) = fun v => node z a v * product z l v from funext (product_cons z a l)]
    exact (node_cont hz (hl a List.mem_cons_self)).mul
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

lemma product_int (hz : z.re ∈ Ico (0:ℝ) 1) (hl : Scales l) :
    IntervalIntegrable (fun v => z * product z l v) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_const.mul (product_cont hz hl)

lemma mixed_one (z : ℂ) (a : ℝ) : mixed z [a] = H z a := by
  unfold mixed H
  congr 1
  funext v
  simp only [product_cons,show product z [] v = 1 by simp [product],node,Kernel.core]
  ring

lemma mixed_swap (z : ℂ) (a b : ℝ) (l : List ℝ) :
    mixed z (a::b::l) = mixed z (b::a::l) := by
  unfold mixed
  simp only [product_cons,mul_left_comm (node z a _)]


end Cells

end Sampling

end Subthree.Marginal.Extreme
