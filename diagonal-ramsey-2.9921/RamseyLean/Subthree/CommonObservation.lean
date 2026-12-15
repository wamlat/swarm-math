import Subthree.SmallPartitions

/-! Simultaneous observation with varying label types and arbitrary
prescribed initial information. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (W i)]

def singleCell (A : Type) : A → A := by
  classical
  exact fun x => Classical.choice (show Nonempty A from ⟨x⟩)

lemma single_size (A : Type) [Fintype A] [DecidableEq A] : size (singleCell A) = 0 := by
  rcases isEmpty_or_nonempty A with h|h
  · simp [size,cells]
  have he : cells (singleCell A) = {singleCell A h.some} := by
    ext i
    rw [mem_singleton,cells,mem_image]
    exact ⟨fun ⟨j,_,hj⟩ => hj.symm,fun hi => ⟨h.some,mem_univ _,hi.symm⟩⟩
  simp [size,he]

def blank (W : ℕ → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (n : ℕ → ℕ) : Partition W n where
  part i := singleCell (W i)
  size_bound := ⟨_,Rates.Slow.constant 0,Eventually.of_forall fun _ => (single_size _).le⟩

namespace Lists

def Observation.cells {R : Lists W L n} (Z : Observation R) : Partition W n :=
  ⟨Z.z,Z.partition_size⟩

def Suitable (R : Lists W L n) (P : Partition W n) :=
  ∃ Z : Observation R, P.Finer Z.cells

lemma Suitable.finer {R : Lists W L n} {P Q : Partition W n} (h : Suitable R P)
    (hq : Q.Finer P) : Suitable R Q := by
  obtain ⟨Z,hz⟩ := h
  exact ⟨Z,hq.trans hz⟩

lemma extend [∀ i, DecidableEq (L i)] (R : Lists W L n) (P : Partition W n) :
    ∃ Q : Partition W n, Q.Finer P ∧ Suitable R Q := by
  obtain ⟨b,hb,h⟩ := P.size_bound
  obtain ⟨Z,hz,_⟩ := R.observe P.part hb h
  refine ⟨Z.cells,?_,Z,Z.cells.refl⟩
  filter_upwards [Z.accurate] with i hi
  have he := hi.finer
  rw [hz] at he
  exact he

theorem simultaneous {D : Type} [Fintype D] {A : D → ℕ → Type}
    [∀ d i, Fintype (A d i)] [∀ d i, DecidableEq (A d i)]
    (R : ∀ d, Lists W (A d) n) (P : Partition W n) :
    ∃ Q : Partition W n, Q.Finer P ∧ ∀ d, Suitable (R d) Q := by
  choose a _ ha using fun d => (R d).extend P
  obtain ⟨Q,hq,h⟩ := P.finite univ a
  exact ⟨Q,hq,fun d => (ha d).finer (h d (mem_univ _))⟩

end Lists
end Subthree.Frob
