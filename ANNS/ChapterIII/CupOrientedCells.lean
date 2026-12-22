module

public import ANNS.ChapterIII.CupChangeVariables

/-! # ANNS III.2, (202)–(203). Oriented top simplices and their fundamental cycle -/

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

/-- The purely combinatorial incidence requirement on oriented top cells. -/
def Pairable (σ : T → Y _⦋p⦌) (o : T → ℤ) : Prop :=
  ∀ q,∀ e : p = q+1,Nonempty (Paired (e ▸ σ : T → Y _⦋q+1⦌) o)

theorem Pairable.closed {σ : T → Y _⦋p⦌} {o : T → ℤ} (h : Pairable σ o) :
    NoBoundary (chain σ o) := by
  intro m e
  subst p
  exact (h m rfl).some.closed m rfl

/-- Only geometric and combinatorial properties of a smooth triangulation
are used here. Intersections along lower-dimensional faces are allowed. -/
structure OrientedCells (A : Atlas M) (p : ℕ) (Y : SSet.{0}) (T : Type) [Fintype T] where
  D : Diagram A Y
  charted : D.Charted
  cell : T → Y _⦋p⦌
  o : T → ℤ
  unit : ∀ i,o i = 1 ∨ o i = -1
  incidence : Pairable cell o
  injective : ∀ i,InjOn (D.param (cell i)) (simplex p)
  oriented : ∀ i,∃ a : (line A).Display,
    Fits (D.param (cell i)) a.base ∧ Oriented (a.e ∘ D.param (cell i)) (o i)
  disjoint : Pairwise fun i j => Disjoint (D.param (cell i) '' interior (simplex p))
    (D.param (cell j) '' interior (simplex p))
  total : (⋃ i,D.param (cell i) '' simplex p) = univ

namespace OrientedCells
variable (R : OrientedCells A p Y T)

def fundamental : Chain Y p := chain R.cell R.o

theorem closed : NoBoundary R.fundamental := R.incidence.closed

/-- Evaluation on the integral fundamental cycle in the given triangulation. -/
def degree : Cohomology Y ℤ p →ₗ[ℤ] ℤ := evaluate ℤ R.fundamental R.closed

def region (i : T) := R.D.param (R.cell i) '' interior (simplex p)

theorem compact (i : T) : IsCompact (R.D.param (R.cell i) '' simplex p) :=
  (simplex_isCompact p).image_of_continuousOn (R.D.continuous R.charted)

theorem region_measurable [T2Space M] [MeasurableSpace M] [BorelSpace M] (i : T) :
    MeasurableSet (R.region i) := by
  let f := R.D.param (R.cell i)
  let B := simplex p \ interior (simplex p)
  have hb : IsCompact B := (simplex_isCompact p).diff isOpen_interior
  have ht := hb.image_of_continuousOn
    ((R.D.continuous (s:=R.cell i) R.charted).mono (show B ⊆ simplex p from sdiff_subset))
  have e : R.region i = f '' simplex p \ f '' B := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨⟨y,interior_subset hy,rfl⟩,?_⟩
      rintro ⟨z,hz,he⟩
      exact hz.2 ((R.injective i hz.1 (interior_subset hy) he).symm ▸ hy)
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      exact ⟨y,Classical.byContradiction fun h => hz ⟨y,⟨hy,h⟩,rfl⟩,rfl⟩
  rw [e]
  exact (R.compact i).measurableSet.diff ht.measurableSet

end OrientedCells

end ANNS.ChapterIII.IntersectionCup
