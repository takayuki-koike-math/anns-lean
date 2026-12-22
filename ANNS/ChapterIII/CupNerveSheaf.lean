module

public import ANNS.ChapterIII.CupCechComparison
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterII.SingularEdgeSpaces

/-! # ANNS III.2, (202)–(203). Integral first Chern classes under II.3.81. -/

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

variable [T2Space M] [ParacompactSpace M]

def nerveToOrdinary (hb : iSup B = ⊤) (hc : Good B) (p : ℕ) :
    Cohomology (orderedNerve B) ℤ p ≃ₗ[ℤ] ANNS.AlgebraicTopology.SingularCohomology M ℤ p :=
  (nerveClasses B p).trans ((nerveEquiv hc.connected ℤ p).trans
    (proposition_3_81_good hb hc ℤ p))

/-- In particular the inverse to κ is obtained from II.3.81, with no
additional assumption of acyclicity of constant sheaves on intersections. -/
def nerveToSheaf (A : Atlas M) (hb : iSup B = ⊤) (hc : Good B) (p : ℕ) :
    Cohomology (orderedNerve B) ℤ p ≃+ Hs (GX M ℤ) p :=
  (nerveToOrdinary hb hc p).toAddEquiv.trans
    (SingularEdge.sheaf (X:=M) A.locally_contractible ℤ p).symm

theorem nerveToSheaf_apply (A : Atlas M) (hb : iSup B = ⊤) (hc : Good B)
    (x : Cohomology (orderedNerve B) ℤ p) :
    nerveToSheaf A hb hc p x = kappa (GX M ℤ) p hb (orderedToCech B p x) := by
  apply (SingularEdge.sheaf (X:=M) A.locally_contractible ℤ p).injective
  rw [SingularEdge.sheaf_kappa,SingularEdge.toSingular_good hb hc,nerveToSheaf,
    AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

open ChernData
variable [Finite K] {E : ∀ k,ChernData (f k)} {l : I → Indices E}
    {D : Diagram A (orderedNerve B)}

theorem nerveToSheaf_classOne (h : IsComplexSpace A.object)
    (hb : iSup B = ⊤) (hc : Good B)
    (hl : ∀ i,B i ≤ commonOpen E (l i)) (hD : D.Charted)
    (hm : Meets D) (d : D.Small (commonOpen E) (l ∘ vertex))
    (k : K) (he : (E k).Represents) :
    nerveToSheaf A hb hc 2 (D.classOne hD d k) =
      Picard.c1 h (Line.cl (f k).obj) :=
  (nerveToSheaf_apply _ _ _ _).trans (sheaf_classOne h hc.connected hb hl hD hm d k he)

theorem nerveToOrdinary_classOne (h : IsComplexSpace A.object)
    (hb : iSup B = ⊤) (hc : Good B)
    (hl : ∀ i,B i ≤ commonOpen E (l i)) (hD : D.Charted)
    (hm : Meets D) (d : D.Small (commonOpen E) (l ∘ vertex))
    (k : K) (he : (E k).Represents) :
    nerveToOrdinary hb hc 2 (D.classOne hD d k) =
      SingularEdge.sheaf (X:=M) A.locally_contractible ℤ 2 (Picard.c1 h (Line.cl (f k).obj)) := by
  rw [← nerveToSheaf_classOne h hb hc hl hD hm d k he,nerveToSheaf,
    AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl


end ANNS.ChapterIII.IntersectionCup
