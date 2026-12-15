import Subthree.TileRange

/-! One complete frequency entry of an integer table. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

open Tables

structure Entry where
  value : Bool → Bool → Digit.Sample
  mag : ℕ
  err : ℕ

namespace Entry

def tile (e : Entry) : Tile :=
  ⟨fun i j => (e.value i j).v,Packed.above e.mag,Packed.above e.err⟩

def Small (e : Entry) :=
  (∀ i j, (e.value i j).Small) ∧ e.mag < Packed.limit ∧ e.err < Packed.limit

def make (u : Bool → Bool → Digit.Sample) (q m f : ℕ) : Entry :=
  ⟨u,Round.result q m D,Round.result q m f⟩

variable {X : Cell} {u : Bool → Bool → Digit.Sample} {q m f : ℕ} {z F : ℂ}

lemma make_small (hu : ∀ i j, (u i j).Small) (hq : val q ≤ 1)
    (hm : val m ≤ 30) (hf : val f ≤ 2) : (make u q m f).Small :=
  ⟨hu,Round.small hq hm (by rw [Round.val_one]; norm_num),Round.small hq hm hf⟩

lemma edge_mem (i : Bool) : edge i ∈ Icc (0:ℝ) 1 := by
  cases i
  · exact start
  exact finish

theorem make_ok (hz : z.re ∈ Ico (0:ℝ) 1) (hq : ‖F‖ ≤ val (upper q))
    (hu : ∀ i j, ‖F*Complex.exp ((X.vertex i j).cgf z) - (u i j).v‖ ≤ slack q)
    (hm : X.Encloses z (val m)) (hf : X.factor z ≤ val f) :
    Tables.Accurate (make u q m f).tile X z F := by
  have hb := Round.mag_lb hq m
  refine ⟨val m,hm,(le_add_of_nonneg_right (Round.slack_nn q)).trans hb,?_⟩
  intro i j
  constructor
  · apply (norm_le_norm_sub_add _ (F*Complex.exp ((X.vertex i j).cgf z))).trans
    rw [norm_sub_rev,add_comm,norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (hm.bound hz (edge_mem i) (edge_mem j)) (norm_nonneg _)) (hu i j)).trans hb
  exact (add_le_add (hu i j) le_rfl).trans (Round.err_lb hq m hf)

end Entry

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
