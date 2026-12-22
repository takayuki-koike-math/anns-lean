module

public import ANNS.ChapterIII.QConvexCharts
public import ANNS.ChapterIII.StrongExhaustionCore

/-! # ANNS III.2.151. Strong and weak q-convexity and completeness on the original complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}

/-- A single smooth exhaustion, with C² ambient tests off a compact set. -/
def QConvex {R : LocRingSpC} (a : IsComplexSpace R) (s : Strength) (q : ℕ) : Prop :=
  ∃ v : R.space → ℝ, CkOn (base a) ∞ v univ ∧ Exhausts v ∧
    ∃ K : Set R.space, IsCompact K ∧ On (base a) s q v Kᶜ

def QComplete {R : LocRingSpC} (a : IsComplexSpace R) (s : Strength) (q : ℕ) : Prop :=
  ∃ v : R.space → ℝ, CkOn (base a) ∞ v univ ∧ Exhausts v ∧ On (base a) s q v univ

theorem QComplete.convex (e : QComplete a s q) : QConvex a s q := by
  obtain ⟨v,d,b,l⟩ := e
  exact ⟨v,d,b,∅,isCompact_empty,fun x _ => l x trivial⟩

theorem QComplete.weak (e : QComplete a s q) : QComplete a .weak q := by
  obtain ⟨v,d,b,l⟩ := e
  exact ⟨v,d,b,fun x hx => At.weak (l x hx)⟩

theorem QConvex.weak (e : QConvex a s q) : QConvex a .weak q := by
  obtain ⟨v,d,b,K,t,l⟩ := e
  exact ⟨v,d,b,K,t,fun x hx => At.weak (l x hx)⟩

theorem QComplete.mono (e : QComplete a s q) (b : q ≤ k) : QComplete a s k := by
  obtain ⟨v,d,r,l⟩ := e
  exact ⟨v,d,r,fun x hx => At.mono (l x hx) b⟩

theorem QConvex.mono (e : QConvex a s q) (b : q ≤ k) : QConvex a s k := by
  obtain ⟨v,d,r,K,t,l⟩ := e
  exact ⟨v,d,r,K,t,fun x hx => At.mono (l x hx) b⟩

theorem strong_one_convex (a : IsComplexSpace R) :
    QConvex a .strong 1 ↔ StronglyOneConvex a := by
  simp only [QConvex,StronglyOneConvex,on_strong_one]

theorem strong_one_complete (a : IsComplexSpace R) :
    QComplete a .strong 1 ↔ StronglyOneComplete a := by
  simp only [QComplete,StronglyOneComplete,on_strong_one]

theorem weak_one_complete (a : IsComplexSpace R) :
    QComplete a .weak 1 ↔
      ∃ v : R.space → ℝ, CkOn (base a) ∞ v univ ∧ Exhausts v ∧ CkPshOn (base a) 2 v univ := by
  simp only [QComplete,on_weak_one]

theorem manifold_convex (m : IsComplexManifold R) :
    QConvex (example_2_31_i m) s q ↔
    ∃ v : R.space → ℝ, m.chart.atlas.RealCOn ∞ v univ ∧ Exhausts v ∧
      ∃ K : Set R.space, IsCompact K ∧ ∀ x ∉ K, Pointwise m.chart.atlas s q v x := by
  let := m.hausdorff
  constructor
  · rintro ⟨v,d,e,K,t,l⟩
    exact ⟨v,(manifold_Ck m isOpen_univ).mp d,e,K,t,
      (manifold_iff m t.isClosed.isOpen_compl).mp l⟩
  rintro ⟨v,d,e,K,t,l⟩
  exact ⟨v,(manifold_Ck m isOpen_univ).mpr d,e,K,t,
    (manifold_iff m t.isClosed.isOpen_compl).mpr l⟩

theorem manifold_complete (m : IsComplexManifold R) :
    QComplete (example_2_31_i m) s q ↔
    ∃ v : R.space → ℝ, m.chart.atlas.RealCOn ∞ v univ ∧ Exhausts v ∧
      ∀ x, Pointwise m.chart.atlas s q v x := by
  constructor
  · rintro ⟨v,d,e,l⟩
    exact ⟨v,(manifold_Ck m isOpen_univ).mp d,e,fun x =>
      (manifold_iff m isOpen_univ).mp l x trivial⟩
  rintro ⟨v,d,e,l⟩
  exact ⟨v,(manifold_Ck m isOpen_univ).mpr d,e,
    (manifold_iff m isOpen_univ).mpr (fun x _ => l x)⟩

end ANNS.ChapterIII.QConvexity
