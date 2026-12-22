module

public import ANNS.ChapterIII.CompactDolbeaultFiniteness
public import ANNS.ChapterIII.FrechetHodgeSplit

/-! # ANNS III.2.120. Evaluation of a smooth form in each Hilbert fibre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)


def globalTest : D.Global p q ≃ₗ[ℂ] Tests P p q :=
  (D.readForm p q).trans (compactTests P p q)

variable (a : P.Inside ⊤) (z : a.val.domain)

def readFibre : Fibre g h p q (a.val.e.symm z) →ₗ[ℂ] Coeff a.val.dim r :=
  quotientMap (E := Tests P p q) (F := Fibre g h p q (a.val.e.symm z))
    (Z := Coeff a.val.dim r) (atFibre g h p q (a.val.e.symm z)) (readAt p q a z)
    (atFibre_onto g h p q _) (atFibre_ker g h p q a z).le

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] [CompactSpace X] in
theorem readFibre_apply (v : Tests P p q) :
    readFibre g h p q a z (atFibre g h p q (a.val.e.symm z) v) = values v.val a z := by
  rw [readFibre,quotientMap_apply]
  rfl

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] [CompactSpace X] in
theorem readFibre_injective : Injective (readFibre g h p q a z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q _ u
  rw [readFibre_apply] at hu
  exact (atFibre_vanish g h v a z).mpr hu

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem readFibre_form (v : D.Global p q) (i : Fin r) :
    readFibre g h p q a z (atFibre g h p q (a.val.e.symm z) (globalTest D p q v)) i =
      Form.point (D.readForm p q v) a.val (a.val.e.symm z) i := by
  rw [readFibre_apply,Form.point_eq _ a.val a.property (a.val.from_domain z.property),
    Display.atPoint,a.val.e.right_inv z.property.1]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
