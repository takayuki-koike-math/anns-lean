module

public import ANNS.ChapterIII.CupBarycentricTiling

/-! # Building the ambient simplicial set from top parameters -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext

variable {K : Type} {f : K → Factor A} {X : SSet.{0}}

namespace TopParameters
open ChartedSubdivision

variable {T : Type} [Fintype T] (s : T → ModelSpace p → M) (o : T → ℤ)
  (h : ∀ i,Signed A (s i) (o i))
  (hu : ∀ i,o i = 1 ∨ o i = -1)
  (hb : NoBoundary (chain (fun i => ordinary (h i)) o))
  (hi : ∀ i,InjOn (s i) (simplex p))
  (hd : Pairwise fun i j => Disjoint (s i '' interior (simplex p)) (s j '' interior (simplex p)))
  (ht : (⋃ i,s i '' simplex p) = univ)

/-- No simplicial set or choice of face involution is needed as input. -/
def build : OrientedCells A p (Space A) T where
  D := diagram A
  charted := charted_diagram A
  cell i := simplexOf (h i)
  o := o
  unit := hu
  incidence := Pairable.reflect
    (⟨fun z => z.val,fun _ _ => rfl⟩ : FaceMap (Space A) (singular M))
    (fun _ _ _ e => Subtype.ext e)
    ((pairable_iff_closed (fun i => ordinary (h i)) o hu).mpr hb)
  injective i := by
    intro x hx y hy e
    rw [on_simplex (h i) hx,on_simplex (h i) hy] at e
    exact hi i hx hy e
  oriented i := by
    obtain ⟨a,ha,_,ho⟩ := h i
    refine ⟨a,?_,ho.congr (fun _ hx => congrArg a.e (on_simplex (h i) hx).symm)⟩
    intro x hx
    rw [on_simplex (h i) hx]
    exact ha hx
  disjoint := by
    intro i j hij
    rw [((on_simplex (h i)).mono interior_subset).image_eq,
        ((on_simplex (h j)).mono interior_subset).image_eq]
    exact hd hij
  total := Eq.trans (congrArg iUnion (funext fun i => (on_simplex (h i)).image_eq)) ht

include h hu hb hi hd ht in
theorem triangulable [T2Space M] [CompactSpace M] : Triangulable A p :=
  (build s o h hu hb hi hd ht).triangulable

theorem signed_of_cells (R : OrientedCells A p Y T) (i : T) :
    Signed A (R.D.param (R.cell i)) (R.o i) := by
  obtain ⟨a,ha,ho⟩ := R.oriented i
  exact ⟨a,ha,(R.D.smooth _).display a ha,ho⟩

end TopParameters
end ANNS.ChapterIII.IntersectionCup
