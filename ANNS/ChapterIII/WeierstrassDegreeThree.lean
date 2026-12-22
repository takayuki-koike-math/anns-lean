module

public import ANNS.ChapterIII.WeierstrassTwist

/-! # ANNS v1.2 p.516. Sections of O(3[o]) and degree three -/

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


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open KodairaEmbedding

theorem degree_three :
    algebraicDegree (curvePure L) (Line.cl (hyperplane L)) = 3 := by
  rw [three_class,map_nsmul,map_nsmul,value_one]
  norm_num

theorem triple_degree :
    algebraicDegree (curvePure L) (Line.cl (tripleLine L)) = 3 := by
  rw [(Line.eq_iff _ _).mpr (triple_iso L),degree_three]

def identify : (hyperplane L).data.Iso (tripleLine L).data :=
  let u := (triple_iso L).some
  ⟨fun x ↦ (u.val x).symm,(tripleLine L).data.inverse (hyperplane L).data u.val u.property⟩

def translated (v : H 3) (x : Torus L) : (tripleLine L).V x :=
  (identify L).val x (evalLine L v x)

theorem translated_good (v : H 3) (x : Torus L) :
    (tripleLine L).data.Good (translated L v) x :=
  ((identify L).property ⟨x,evalLine L v x⟩).comp
    (F := fun y ↦ (⟨y,evalLine L v y⟩ :
      Bundle.TotalSpace (H 1) (hyperplane L).V)) (eval_good L v x)

def onTriple (v : H 3) : Global (tripleLine L) :=
  (tripleLine L).data.fromSheaf ⊤
    (KodairaEmbedding.ofGood (tripleLine L) (translated L v) (translated_good L v))

theorem ev_onTriple (v : H 3) (x : Torus L) :
    ev (tripleLine L) x (onTriple L v) = (identify L).val x (evalLine L v x) :=
  sectionAt_ofGood (tripleLine L) (translated L v) (translated_good L v) x

theorem triple_ext {s t : Global (tripleLine L)}
    (he : ∀ x, ev (tripleLine L) x s = ev (tripleLine L) x t) : s = t := by
  apply Subtype.ext
  funext x
  exact he x.val

/-- The three coordinate sections on the divisor line. -/
def tripleSystem : H 3 →ₗ[ℂ] Global (tripleLine L) where
  toFun := onTriple L
  map_add' a b := by
    apply triple_ext
    intro x
    rw [map_add,ev_onTriple,ev_onTriple,ev_onTriple]
    simp only [evalLine,map_add]
  map_smul' c a := by
    apply triple_ext
    intro x
    rw [RingHom.id_apply,map_smul,ev_onTriple,ev_onTriple]
    simp only [evalLine,map_smul]

theorem realizes_triple : Realizes (tripleSystem L) (parametrization L) := by
  refine ⟨(bySections_iff (n:=2)).mpr ?_,(param_embedding L).toEmbedding,⟨identify L⟩⟩
  intro x
  rw [← kernel_evaluation]
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change evalLine L v x = 0 ↔ ev (tripleLine L) x (onTriple L v) = 0
  rw [ev_onTriple,LinearEquiv.map_eq_zero_iff]

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
