module

public import ANNS.ChapterIII.CupAdditivity
public import ANNS.ChapterIII.CupNerveSheaf

/-! # ANNS III.2, (202)–(203). A formula in terms of classes in the Picard group. -/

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

variable {I : Type} {B : I → Opens M} (hb : iSup B = ⊤) (hc : Good B)
    (h : IsComplexSpace A.object)
open ChernData

/-- Čech class of an arbitrary holomorphic line bundle, via II.3.81. -/
def nerveC1 (L : HolBundle.Object A 1) : Cohomology (orderedNerve B) ℤ 2 :=
  (nerveToSheaf A hb hc 2).symm (Picard.c1 h (Line.cl L))

variable {f : Fin n → Factor A} {E : ∀ k,ChernData (f k)} {l : I → Indices E}

omit [MeasurableSpace M] [BorelSpace M] in
theorem nerveC1_eq (hl : ∀ i,B i ≤ commonOpen E (l i))
    (R : OrientedCells A (2*n) (orderedNerve B) T) (hm : Meets R.D)
    (d : R.D.Small (commonOpen E) (l ∘ vertex)) (he : ∀ k,(E k).Represents) :
    (fun i => nerveC1 hb hc h (f i).obj) = R.D.classOne R.charted d :=
  funext fun i => (nerveToSheaf A hb hc 2).symm_apply_eq.mpr
    (nerveToSheaf_classOne h hb hc hl R.charted hm d i (he i)).symm

/-- Evaluate the integral cup product of the actual first Chern classes. -/
theorem formula_203_picard (hl : ∀ i,B i ≤ commonOpen E (l i))
    (R : OrientedCells A (2*n) (orderedNerve B) T) (hm : Meets R.D)
    (d : R.D.Small (commonOpen E) (l ∘ vertex)) (he : ∀ k,(E k).Represents) :
    topNumber g f = (R.degree (topCup (fun i => nerveC1 hb hc h (f i).obj)) : ℂ) := by
  rw [nerveC1_eq hb hc h hl R hm d he]
  exact formula_203 g f R d


end ANNS.ChapterIII.IntersectionCup
