module

public import ANNS.ChapterIII.CupPicardRepresentatives

/-! # ANNS III.2, (202)–(203). The pairing on Picard classes, normalized curvature, and singular cycles. -/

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

variable [T2Space M] [CompactSpace M] (b : A.Pure n) (ht : Triangulable A (2*n))
open ChernData

section
variable [μ : MeasurableSpace M] [BorelSpace M] {b} (g : Fundamental.Metric b)

theorem pairing_cast (L : Fin n → Picard.Classes A.object) :
    (pairing b ht L : ℂ) = topNumber g (equipped A ∘ L) := by
  have he : μ = borel M := BorelSpace.measurable_eq
  subst μ
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact (cast_number (Tangent.Hermitian.choose b) ht _).trans
    (topNumber_metric (Tangent.Hermitian.choose b) g _)

theorem pairing_curvature (f : Fin n → Factor A) :
    (pairing b ht (fun i => Line.cl (f i).obj) : ℂ) = topNumber g f := by
  rw [pairing_cast ht g]
  exact topNumber_congr g fun i =>
    cl_congr (space A) _ _ (congrArg _ (equipped_class A _))

theorem pairing_surface {a : A.Pure 2} (G : Fundamental.Metric a)
    (ht : Triangulable A 4) (v w : Factor A) :
    (pairing a ht ![Line.cl v.obj,Line.cl w.obj] : ℂ) =
      intersection G v.metric w.metric := by
  rw [← ChernProduct.formula_202]
  have he : ![Line.cl v.obj,Line.cl w.obj] =
      fun i => Line.cl (![v,w] i).obj := by funext i; fin_cases i <;> rfl
  rw [he,pairing_curvature ht G]

end

/-- First Chern class on the Picard group, in singular cohomology. -/
def singularC1 (A : Atlas M) : Picard.Classes A.object →+ Ordinary M 2 :=
  (SingularEdge.sheaf (X:=M) A.locally_contractible ℤ 2).toAddMonoidHom.comp
    (Picard.c1 (space A))

def classProduct (A : Atlas M) (L : Fin n → Picard.Classes A.object) : Ordinary M (2*n) :=
  ordinaryProduct (singularC1 A ∘ L)

theorem pairing_fundamental (f : Fin n → Factor A) (R : OrientedCells A (2*n) Y T)
    {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (d : R.D.Small (commonOpen E) l) (he : ∀ k,(E k).Represents) :
    pairing b ht (fun i => Line.cl (f i).obj) =
      R.fundamentalValue (classProduct A (fun i => Line.cl (f i).obj)) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  apply Int.cast_injective (α:=ℂ)
  exact (pairing_curvature ht (Tangent.Hermitian.choose b) f).trans
    (formula_203_ordinary (Tangent.Hermitian.choose b) (space A) f R d he)

/-- Every Picard tuple admits a sufficiently fine oriented triangulation
on which the ordinary integral cup product evaluates to its intersection number. -/
theorem pairing_ordinary (L : Fin n → Picard.Classes A.object) :
    ∃ (Y : SSet.{0}) (N : ℕ) (R : OrientedCells A (2*n) Y (Fin N)),
      pairing b ht L = R.fundamentalValue (classProduct A L) := by
  obtain ⟨E,he⟩ := family (equipped A ∘ L)
  obtain ⟨Y,N,R,l,d⟩ := ht _ (common_total E)
  refine ⟨Y,N,R,?_⟩
  simpa only [Function.comp_apply,equipped_class] using
    pairing_fundamental b ht (equipped A ∘ L) R d he


end ANNS.ChapterIII.IntersectionCup
