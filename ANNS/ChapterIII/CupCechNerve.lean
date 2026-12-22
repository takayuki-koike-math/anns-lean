module

public import ANNS.ChapterIII.CupChernProduct
public import ANNS.ChapterII.TopologicalComparisonSheaf

/-! # ANNS III.2, (202)–(203). The ordinary Čech nerve as a simplicial set. -/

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


/-- All tuples with nonempty intersection, repetitions allowed as in I.7.24. -/
def orderedNerve (B : I → Opens M) : SSet.{0} where
  obj p := Tuple (sets B) p.unop.len
  map f := ↾(CechCochains.restrict (sets B) f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def vertex (x : (orderedNerve B) _⦋0⦌) : I :=
  (show Tuple (sets B) 0 from x).val 0

def simplexTuple (x : (orderedNerve B) _⦋p⦌) : Tuple (sets B) p := x

theorem nerve_labels (l : I → J) (x : (orderedNerve B) _⦋p⦌) :
    labels (l ∘ vertex) x = l ∘ (simplexTuple x).val := by
  funext i
  change l ((simplexTuple x).val ⟨i.val+0,_⟩) = l ((simplexTuple x).val i)
  rfl

def nerveClasses (B : I → Opens M) (p : ℕ) :
    Cohomology (orderedNerve B) ℤ p ≃ₗ[ℤ] ANNS.Integral.CechComplexCoefficients.Cohomology (sets B) ℤ p :=
  LinearEquiv.refl ℤ _

def orderedToCech (B : I → Opens M) (p : ℕ) :
    Cohomology (orderedNerve B) ℤ p →ₗ[ℤ] Hc (GX M ℤ) B p :=
  (toCech B ℤ p).comp (nerveClasses B p).toLinearMap

theorem orderedToCech_proj (z : Z (orderedNerve B) ℤ p) :
    orderedToCech B p (proj (orderedNerve B) ℤ p z) =
      Comparison.cl (toSections B ℤ p z.val) (TopologicalComparison.closed
        (U:=B) (G:=ℤ) (n:=p) z) := rfl


end ANNS.ChapterIII.IntersectionCup
