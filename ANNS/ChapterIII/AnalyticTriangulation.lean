module

public import ANNS.ChapterIII.CompatibleFamily
public import ANNS.ChapterIII.RealAnalyticCharts
public import ANNS.ChapterIII.ClosedAnalyticImage
public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2.55. Triangulating a complex manifold with finitely many analytic subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open SimplicialStars SimplicialStars.Cells Triangulations Underlying

/-- The open-simplex part of [Lo1, §3, Theorem 2, p.464], restricted to
real-analytic equations in even-dimensional real coordinate spaces.
An explicit hypothesis, with no conclusion about nested subcomplexes. -/
def RealTriangulation : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (C : X → Chart X) (n : ℕ), RealAtlas C n → ∀ (k : ℕ) (S : Fin k → Set X),
      (∀ i, RealZero C (S i)) →
      ∃ c : Topology.CWComplex (univ : Set X), letI := c;
        Nonempty (Structure X) ∧ ∀ i, Adapted (S i)

def Triangulates {X : Type} [TopologicalSpace X] (A : Set X) (B : Fin m → Set X) : Prop :=
  ∃ c : Topology.CWComplex (univ : Set X), letI := c;
    ∃ t : T2Space X, letI := t;
      ∃ T : Structure X, Compatible T A B

theorem ambient_triangulation (lo : RealTriangulation)
    (h : IsComplexManifold R) (hn : PureDim R n) (ha : AnalyticSubset R A)
    {Z : Fin m → Set R.space} (hz : ∀ j, AnalyticSubset R (Z j)) (he : ∀ j, Z j ⊆ A) :
    Triangulates A Z := by
  let := h.hausdorff
  let := h.countable
  choose a hd using fun x ↦ (hn x).patch
  let S : Fin (m+1) → Set R.space := Fin.cons A Z
  have hs (i : Fin (m+1)) : RealZero (ComplexGeometry.induced a).chart (S i) := by
    cases i using Fin.cases with
    | zero => exact real_zero a ha
    | succ j => simpa only [S,Fin.cons_succ] using real_zero a (hz j)
  obtain ⟨c,⟨T⟩,hc⟩ := lo R.space (ComplexGeometry.induced a).chart n (forget (ComplexGeometry.induced a) hd) (m+1) S hs
  exact ⟨c,h.hausdorff,T,compatible T (analytic_closed ha) (hc 0)
    (fun j ↦ analytic_closed (hz j)) (fun j ↦ by simpa only [S,Fin.cons_succ] using hc j.succ) he⟩

/-- Includes the case of empty A. Subsets of A carry their analytic-space meaning. -/
theorem theorem_2_55 (lo : RealTriangulation)
    (h : IsComplexManifold R) (hn : PureDim R n) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j ↦ (vanishing R A).j '' B j) := by
  have hf := finite_vanishing (example_2_31_i h) ha
  refine ambient_triangulation lo h hn ha
    (fun j ↦ IdealComparison.image_analytic _ (B j) hf (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
