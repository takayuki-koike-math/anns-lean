module

public import ANNS.ChapterIII.CupCechSubordination

/-! # ANNS III.2, (202)–(203). The sheaf class read from a subordinate triangulation. -/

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

variable {D : Diagram A (orderedNerve B)} {r : Refinement C B}

theorem orderedToCech_read (hc : ConnectedIntersections B)
    (hD : D.Charted) (hm : Meets D) (d : D.Small C (r.index ∘ vertex))
    (z : Comparison.A (GX M ℤ) C p) (hz : Comparison.d (GX M ℤ) C p z = 0) :
    orderedToCech B p (proj _ ℤ p (d.readZ hD z hz)) =
      onH (GX M ℤ).obj r p (Comparison.cl z hz) := by
  rw [orderedToCech_proj,cl_pull]
  exact cl_eq_mk _ _ _ _ (toSections_read hc hD hm d z)

open ChernData

variable [Finite K] {E : ∀ k,ChernData (f k)} {l : I → Indices E}

def refineFactor (hl : ∀ i,B i ≤ commonOpen E (l i)) (k : K) :
    Refinement (E k).cover.W B :=
  ⟨fun i => l i k,fun i => (hl i).trans (common_le E (l i) k)⟩

theorem orderedToCech_classOne (hc : ConnectedIntersections B)
    (hl : ∀ i,B i ≤ commonOpen E (l i)) (hD : D.Charted)
    (hm : Meets D) (d : D.Small (commonOpen E) (l ∘ vertex)) (k : K) :
    orderedToCech B 2 (D.classOne hD d k) =
      onH (GX M ℤ).obj (refineFactor hl k) 2
        (Comparison.cl (E k).z (E k).closed) :=
  orderedToCech_read (r:=refineFactor hl k) hc hD hm (d.factor k) (E k).z (E k).closed

theorem sheaf_classOne [T2Space M] [ParacompactSpace M] (h : IsComplexSpace A.object)
    (hc : ConnectedIntersections B) (hb : iSup B = ⊤)
    (hl : ∀ i,B i ≤ commonOpen E (l i)) (hD : D.Charted)
    (hm : Meets D) (d : D.Small (commonOpen E) (l ∘ vertex))
    (k : K) (he : (E k).Represents) :
    kappa (GX M ℤ) 2 hb (orderedToCech B 2 (D.classOne hD d k)) =
      Picard.c1 h (Line.cl (f k).obj) := by
  rw [orderedToCech_classOne hc hl hD hm d,kappa_refine _ (E k).cover.total]
  exact (E k).picard he h


end ANNS.ChapterIII.IntersectionCup
