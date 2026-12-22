module

public import ANNS.ChapterIII.WeierstrassHyperplane

/-! # ANNS v1.2 p.516. The three homogeneous coordinates as a linear system -/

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


open KodairaEmbedding

theorem eval_good (v : H 3) (x : Torus L) : (hyperplane L).data.Good (evalLine L v) x := by
  obtain ⟨i,hi⟩ := QuotientLine.covers (n:=2) (parametrization L x)
  apply ((hyperplane L).data.good_iff (i := QuotientLine.display i) hi).mpr
  apply Atlas.good_pi.mpr
  intro j
  rw [Subsingleton.elim j 0]
  have h := (Tautological.good_normalized (basis 2) (pivot i)
    (p := parametrization L x) hi.1).comp (param_regular L x)
  let u := ((row 2).toLinearMap.flip v).toContinuousLinearMap
  apply (h.postcomp (u.analyticAt _)).congr
  filter_upwards [(patchAt L i).isOpen.eventually_mem (show x ∈ patchAt L i from hi)] with y hy
  exact (read_eval L i hy v).symm

def sectionOf (v : H 3) : Global (hyperplane L) :=
  (hyperplane L).data.fromSheaf ⊤
    (KodairaEmbedding.ofGood (hyperplane L) (evalLine L v) (eval_good L v))

theorem ev_sectionOf (v : H 3) (x : Torus L) :
    ev (hyperplane L) x (sectionOf L v) = evalLine L v x :=
  sectionAt_ofGood (hyperplane L) (evalLine L v) (eval_good L v) x

theorem global_ext {s t : Global (hyperplane L)}
    (he : ∀ x, ev (hyperplane L) x s = ev (hyperplane L) x t) : s = t := by
  apply Subtype.ext
  funext x
  exact he x.val

def sections : H 3 →ₗ[ℂ] Global (hyperplane L) where
  toFun := sectionOf L
  map_add' a b := by
    apply global_ext
    intro x
    rw [map_add,ev_sectionOf,ev_sectionOf,ev_sectionOf]
    exact map_add (evaluation (n:=2) (parametrization L x)) _ _
  map_smul' c a := by
    apply global_ext
    intro x
    rw [RingHom.id_apply,map_smul,ev_sectionOf,ev_sectionOf]
    exact map_smul (evaluation (n:=2) (parametrization L x)) _ _

theorem ev_sections (v : H 3) (x : Torus L) :
    ev (hyperplane L) x (sections L v) = evaluation (n:=2) (parametrization L x) v :=
  ev_sectionOf L v x

theorem section_system : BySections (sections L) (parametrization L) := by
  apply (bySections_iff (n:=2)).mpr
  intro x
  rw [← kernel_evaluation]
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change evaluation (n:=2) (parametrization L x) v = 0 ↔ ev (hyperplane L) x (sections L v) = 0
  rw [ev_sections]

theorem realizes : Realizes (sections L) (parametrization L) :=
  ⟨section_system L,(param_embedding L).toEmbedding,
    ⟨((bySections_iff (n:=2)).mp (section_system L)).pullbackIso⟩⟩

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
