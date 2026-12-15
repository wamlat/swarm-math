import Subthree.ClusterTables

/-! The left and right pattern tests are binary list families and inherit the original graph exclusions. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}

variable [∀ i, DecidableEq (L i)]

def localRow (R : Lists W L n) (M : ∀ i, L i → L i → ℝ) (r : ℕ) (i : ℕ) (x : W i) (l : L i) :=
  encodeRow (M i) r l (R.f i x)

def stage (R : Lists W L n) (M : ∀ i, L i → L i → ℝ) (r : ℕ) (b : Patterns r → Code r) :=
  R.copies (A := Patterns r) (fun i => copyTest (R.f i) (R.localRow M r i) b)
    (R.valid.mono fun _ hi => copy_range hi _ _)

lemma Binary.stage (h : R.Binary) (M : ∀ i, L i → L i → ℝ) (r : ℕ) (b : Patterns r → Code r) :
    (R.stage M r b).Binary :=
  fun i => Bits.copy (u := R.f i) (h i) (R.localRow M r i) b

def leftStage (R S : Lists W L n) (r : ℕ) := R.stage (R.larger S) r Prod.fst

def rightStage (R S : Lists W L n) (r : ℕ) := S.stage (R.larger S) r Prod.snd

theorem stage_relation (R S : Lists W L n) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (r : ℕ) :
    Relation (R.leftStage S r) (R.rightStage S r)
      (fun i => pullPairs (Patterns r) (R.distinctGroups S i)) :=
  (relation R S h hn).pull
    (R.valid.mono fun _ hi => copy_range hi _ _) (S.valid.mono fun _ hi => copy_range hi _ _)

lemma stage_matches (R S : Lists W L n) (r i : ℕ) (w : Loeb.Pair W i) (t : L i × Patterns r) :
    t ∈ (R.leftStage S r).found (R.rightStage S r) i w ↔
      t.1 ∈ R.found S i w ∧ t.2 = record (R.larger S i) r (R.f i) (S.f i) w t.1 :=
  copy_matches _ _ (R.localRow (R.larger S) r i) (S.localRow (R.larger S) r i) w t

end Subthree.Frob.Lists
