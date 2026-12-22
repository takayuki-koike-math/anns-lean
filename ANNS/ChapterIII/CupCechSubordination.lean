module

public import ANNS.ChapterIII.CupCechNerve

/-! # ANNS III.2, (202)–(203). Restriction to a subordinate triangulation. -/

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

variable {I J : Type} {B : I → Opens M} {C : J → Opens M}
open ANNS.CechCochains (Tuple)

/-- In the open-star cover one may use the barycenter.
Only the intersection with the image is required. -/
def Meets (D : Diagram A (orderedNerve B)) : Prop :=
  ∀ {p : ℕ} (s : (orderedNerve B) _⦋p⦌),∃ y ∈ simplex p,
    D.param s y ∈ meet B (simplexTuple s).val

variable {D : Diagram A (orderedNerve B)} {r : Refinement C B}
    {G : Type} [AddCommGroup G]

theorem toSections_read (hc : ConnectedIntersections B)
    (hD : D.Charted) (hm : Meets D) (d : D.Small C (r.index ∘ vertex))
    (z : Comparison.A (GX M G) C p) :
    toSections B G p (d.readCech p z) = OrderedCech.pull (GX M G).obj r p z := by
  funext t
  apply Subtype.ext
  funext x
  let s : (orderedNerve B) _⦋p⦌ := tupleAt t x
  obtain ⟨y,hy,hy'⟩ := hm s
  change d.readCech p z s = (OrderedCech.pull (GX M G).obj r p z t).val x
  rw [d.read_at hD z s hy]
  let a := OrderedCech.pull (GX M G).obj r p z t
  let : PreconnectedSpace (meet B t) := hc p t
  have ha : IsLocallyConstant a.val := a.property
  refine Eq.trans ?_ (ha.apply_eq_of_preconnectedSpace ⟨D.param s y,hy'⟩ x)
  exact Diagram.Small.cech_congr z (nerve_labels r.index s) (d.fits s hy)
    (refine_le r t hy') rfl


end ANNS.ChapterIII.IntersectionCup
