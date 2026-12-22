module

public import ANNS.ChapterIII.CupTopNumber

/-! # ANNS III.2, (202)–(203). Integer-valued intersections. -/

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

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

open ChernData

/-- Existence of arbitrarily fine finite smooth oriented triangulations.
This assumption refers only to open covers and geometry. -/
def Triangulable (A : Atlas M) (p : ℕ) : Prop :=
  ∀ {I : Type} (B : I → Opens M),iSup B = ⊤ →
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A p Y (Fin N)) (l : Y _⦋0⦌ → I),
      R.D.Small B l

variable (ht : Triangulable A (2*n)) (f : Fin n → Factor A)

include ht in
theorem integral_exists : ∃! m : ℤ,topNumber g f = (m : ℂ) := by
  obtain ⟨E,_⟩ := family f
  obtain ⟨Y,N,R,l,h⟩ := ht _ (common_total E)
  refine ⟨_,formula_203 g f R h,fun m hm => ?_⟩
  exact Int.cast_injective (α:=ℂ) (hm.symm.trans (formula_203 g f R h))

/-- Intersection number as an integer, with the triangulation erased. -/
def number (ht : Triangulable A (2*n)) (f : Fin n → Factor A) : ℤ :=
  (integral_exists g ht f).exists.choose

@[simp] theorem cast_number : (number g ht f : ℂ) = topNumber g f :=
  (integral_exists g ht f).exists.choose_spec.symm

theorem number_degree (R : OrientedCells A (2*n) Y T)
    {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (h : R.D.Small (commonOpen E) l) :
    number g ht f = R.degree (topCup (R.D.classOne R.charted h)) := by
  apply Int.cast_injective (α:=ℂ)
  rw [cast_number,formula_203 g f R h]

theorem number_perm (σ : Equiv.Perm (Fin n)) :
    number g ht (f ∘ σ) = number g ht f := by
  apply Int.cast_injective (α:=ℂ)
  rw [cast_number,cast_number,ChernProduct.formula_203]

theorem number_metric (g' : Fundamental.Metric b) :
    number g ht f = number g' ht f := by
  apply Int.cast_injective (α:=ℂ)
  rw [cast_number,cast_number,topNumber_metric g g']

theorem number_congr {f' : Fin n → Factor A}
    (e : ∀ i,ChernProduct.cl (f i) = ChernProduct.cl (f' i)) :
    number g ht f = number g ht f' := by
  apply Int.cast_injective (α:=ℂ)
  rw [cast_number,cast_number,topNumber_congr g e]


end ANNS.ChapterIII.IntersectionCup
