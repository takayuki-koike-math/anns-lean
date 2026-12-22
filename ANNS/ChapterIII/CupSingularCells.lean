module

public import ANNS.ChapterIII.CupFaceMap
public import ANNS.ChapterIII.CupOrientedCells
public import ANNS.ChapterI.SimplexStandardFaces
public import ANNS.ChapterII.SingularEdgeSpaces

/-! # ANNS III.2, (202)–(203). The ordinary singular cycle underlying a triangulation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

open ANNS.SmallSingular (singular)
variable {I : Type} {B : I → Opens M} {l : Y _⦋0⦌ → I}

namespace Diagram
variable (D : Diagram A Y) (c : D.Charted)

def ordinary (c : D.Charted) : FaceMap Y (singular M) where
  app {p} s := ULift.up (TopCat.ofHom ⟨fun x => D.param s (fromStandard p x.down).val,
    (continuousOn_iff_continuous_domRestrict.mp (D.continuous (s:=s) c)).comp
      ((continuous_fromStandard p).comp continuous_uliftDown)⟩)
  face {p} s i := by
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change D.param (Y.δ i s) (fromStandard p x.down).val =
      D.param s (fromStandard (p+1) (x.down.map i.succAbove)).val
    rw [fromStandard_face]
    exact D.faces s i (fromStandard p x.down).property

theorem ordinary_apply (s : Y _⦋p⦌) (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    ((D.ordinary c).app s).down.hom x = D.param s (fromStandard p x.down).val := rfl

theorem ordinary_vertex (s : Y _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((D.ordinary c).app s) = D.param s 0 :=
  congrArg (D.param s) (Subsingleton.elim _ _)

end Diagram

omit [Fintype T] in
theorem map_pairable {σ : T → Y _⦋p⦌} {o : T → ℤ} (h : Pairable σ o)
    {X : SSet.{0}} (u : FaceMap Y X) : Pairable (fun i => u.app (σ i)) o := by
  intro q e
  subst p
  obtain ⟨P⟩ := h q rfl
  exact ⟨⟨P.mate,P.twice,fun i =>
    (u.face _ _).symm.trans ((congrArg u.app (P.same i)).trans (u.face _ _)),P.opposite,P.unit⟩⟩

namespace OrientedCells
variable (R : OrientedCells A p Y T)

def singularChain : Chain (singular M) p :=
  chain (fun i => (R.D.ordinary R.charted).app (R.cell i)) R.o

theorem singularClosed : NoBoundary R.singularChain :=
  (map_pairable R.incidence (R.D.ordinary R.charted)).closed

theorem evaluate_pull (z : Cohomology (singular M) ℤ p) :
    evaluate ℤ R.singularChain R.singularClosed z =
      R.degree ((R.D.ordinary R.charted).pull ℤ p z) := by
  obtain ⟨a,rfl⟩ := (IntersectionCup.B (singular M) ℤ p).mkQ_surjective z
  change valueAt ℤ R.singularChain a.val =
    valueAt ℤ R.fundamental ((R.D.ordinary R.charted).read ℤ p a.val)
  rw [singularChain,fundamental,valueAt_chain,valueAt_chain]
  rfl

end OrientedCells


end ANNS.ChapterIII.IntersectionCup
