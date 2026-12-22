module

public import ANNS.ChapterIII.WeierstrassPlaneEmbedding
public import ANNS.ChapterIII.KodairaEmbeddingTheorem
public import ANNS.ChapterIII.CurveIndexFormula

/-! # ANNS v1.2 p.516. Local frames of the pulled back hyperplane line -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


theorem compactTorus : CompactSpace (Torus L) := FiberExpansion.Elliptic.compact _
theorem connectedTorus : ConnectedSpace (Torus L) := FiberExpansion.Elliptic.connected _
theorem hausdorffTorus : T2Space (Torus L) := (param_embedding L).embedding.t2Space

attribute [local instance] compactTorus connectedTorus hausdorffTorus

abbrev curvePure : (torusAtlas L).Pure 1 := FiberExpansion.Elliptic.curveDim _
abbrev surface := (torusAtlas L).object

/-- M in the elliptic case of III.2.177. -/
abbrev hyperplane := (dualLine 2).data.pullObject (param_regular L)

abbrev patchAt (i : Fin 3) : Opens (Torus L) :=
  (hyperplane L).data.U (QuotientLine.display (n:=2) i)

def entry (i k : Fin 3) (x : Torus L) : ℂ :=
  ANNS.Projective.normalized (lead (pivot (n := 2) i)) (parametrization L x) k

theorem on_patch (i : Fin 3) (z : ℂ) :
    project L z ∈ patchAt L i ↔ coordinates L z i ≠ 0 := by
  change plane L z ∈ (QuotientLine.display (n := 2) i).base ↔ _
  rw [display_mem]
  exact mem_chartDomain_mk _ _ _

theorem entry_project (i k : Fin 3) (z : ℂ) :
    entry L i k (project L z) = coordinates L z k / coordinates L z i := by
  unfold entry
  rw [parametrization_project,plane,normalized_mk,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem entry_good (i k : Fin 3) {x : Torus L} (hx : x ∈ patchAt L i) :
    (torusAtlas L).Good (entry L i k) x := by
  have h := (Tautological.good_normalized (basis 2) (pivot (n:=2) i)
    (p := parametrization L x) hx.1).comp (param_regular L x)
  exact Atlas.good_pi.mp h k

abbrev evalLine (v : H 3) (x : Torus L) : (hyperplane L).V x :=
  evaluation (n:=2) (parametrization L x) v

theorem read_eval (i : Fin 3) {x : Torus L} (hx : x ∈ patchAt L i) (v : H 3) :
    (hyperplane L).data.read (QuotientLine.display (n:=2) i) x (evalLine L v x) 0 =
      evaluation (n:=2) (parametrization L x) v
        (Tautological.generator (pivot (n:=2) i) (parametrization L x)) := by
  have h := ((dualLine 2).data.baseCoordinates (param_regular L)).read_eq
    (i := QuotientLine.display i) (x:=x) hx (evalLine L v x)
  exact (congrFun h 0).trans (local_read (p := parametrization L x) (i := i) hx _)

theorem read_basis (i k : Fin 3) {x : Torus L} (hx : x ∈ patchAt L i) :
    (hyperplane L).data.read (QuotientLine.display (n:=2) i) x
      (evalLine L (Pi.single k 1) x) 0 = entry L i k x := by
  rw [read_eval L i hx,evaluation_apply,dotProduct_single_one]
  rfl

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
