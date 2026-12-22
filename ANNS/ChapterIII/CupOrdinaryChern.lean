module

public import ANNS.ChapterIII.CupTopPull
public import ANNS.ChapterIII.CupPicard
public import ANNS.ChapterIII.CupEdgeDescent

/-! # ANNS III.2, (202)–(203). The ordinary singular integral first Chern class. -/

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

open ANNS.SmallSingular (singular)
open ChernData
variable (h : IsComplexSpace A.object)

/-- Use precisely the comparison map of II.3.81, on the class of III.2.22. -/
def ordinaryC1 (L : HolBundle.Object A 1) : Ordinary M 2 :=
  SingularEdge.sheaf (X:=M) A.locally_contractible ℤ 2 (Picard.c1 h (Line.cl L))

section
variable [Finite K] {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    {D : Diagram A Y} (c : D.Charted) (d : D.Small (commonOpen E) l)

omit [MeasurableSpace M] [BorelSpace M] in
theorem ordinaryC1_pull (k : K) (he : (E k).Represents) :
    (D.ordinary c).pull ℤ 2 ((singIso M 2).symm (ordinaryC1 h (f k).obj)) =
      D.classOne c d k := by
  rw [ordinaryC1,← (E k).picard he h,SingularEdge.sheaf_kappa]
  exact Edge.small_comparison c (d.factor k) (E k).cover.total (E k).closed

end

def ordinaryCup (u v : Ordinary M 2) : Ordinary M 4 :=
  singIso M 4 (cup (p:=2) (q:=2) rfl ((singIso M 2).symm u) ((singIso M 2).symm v))

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem ordinaryProduct_pair (v : Fin 2 → Ordinary M 2) :
    ordinaryProduct v = ordinaryCup (v 0) (v 1) := by
  rw [ordinaryProduct,topCup_pair]
  rfl

/-- The right side involves only ordinary singular cohomology and an
ordinary integer cycle. No good cover is needed. -/
theorem formula_203_ordinary (f : Fin n → Factor A) (R : OrientedCells A (2*n) Y T)
    {E : ∀ k,ChernData (f k)} {l : Y _⦋0⦌ → Indices E}
    (d : R.D.Small (commonOpen E) l) (he : ∀ k,(E k).Represents) :
    topNumber g f =
      (R.fundamentalValue (ordinaryProduct fun i => ordinaryC1 h (f i).obj) : ℂ) := by
  rw [R.fundamentalValue_product,formula_203 g f R d]
  have ha := funext fun i => ordinaryC1_pull h R.charted d i (he i)
  rw [ha]

theorem formula_202_ordinary {a : A.Pure 2} (G : Fundamental.Metric a) (v w : Factor A)
    (R : OrientedCells A 4 Y T) {E : ∀ k,ChernData (![v,w] k)}
    {l : Y _⦋0⦌ → Indices E} (d : R.D.Small (commonOpen E) l) (he : ∀ k,(E k).Represents) :
    intersection G v.metric w.metric =
      (R.fundamentalValue (ordinaryCup (ordinaryC1 h v.obj) (ordinaryC1 h w.obj)) : ℂ) := by
  rw [← ChernProduct.formula_202,formula_203_ordinary G h ![v,w] R d he,ordinaryProduct_pair]
  rfl


end ANNS.ChapterIII.IntersectionCup
