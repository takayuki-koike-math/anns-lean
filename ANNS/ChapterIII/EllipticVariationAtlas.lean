module

public import ANNS.ChapterIII.EllipticVariationChange
public import ANNS.ChapterIII.AdjunctionDifferential

/-! # ANNS Exercise III.1. A proper surjective holomorphic family over the upper half-plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open FiberExpansion.Elliptic

def baseChart : OpenPartialHomeomorph base (H 1) :=
  (base.openPartialHomeomorphSubtypeCoe ⟨center⟩).trans toPlane.symm.toHomeomorph.toOpenPartialHomeomorph

theorem base_source (b : base) : b ∈ baseChart.source := ⟨trivial,trivial⟩

def parameter : Atlas base where
  chart _ := ⟨1,baseChart⟩
  mem := base_source
  transition _ _ _ hx _ := Chart.identity (a:=⟨1,baseChart⟩) hx

theorem param_pure : parameter.Pure 1 := fun _ => rfl

def surface : Atlas Total where
  chart y := ⟨2,coords y.2⟩
  mem := coord_mem
  transition _ _ x hp hq := by
    refine ⟨continuousAt_id,?_⟩
    have h := coord_change hp hq
    exact (((shift _).analyticAt _).add analyticAt_const).congr h.symm

theorem pure : surface.Pure 2 := fun _ => rfl

abbrev project : Total → base := Prod.fst

theorem proper : IsProperMap project := isProperMap_fst_of_compactSpace

theorem onto : Surjective project := fun t => ⟨(t,0),rfl⟩

def first : H 2 →L[ℂ] H 1 := toPlane.symm.toContinuousLinearMap.comp
  (ContinuousLinearMap.proj (0:Fin 2))

theorem project_eq (p : Torus) (x : Total) :
    baseChart ∘ project ∘ (coords p).symm =ᶠ[𝓝 (coords p x)] first := by
  rw [coord_symm]
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (base.isOpen.eventually_mem (in_base p x))] with z hz
  have h : z 0 ∈ base := hz
  exact congrArg toPlane.symm (show (asBase (z 0):ℂ) = z 0 by simp [asBase,h])

theorem regular : surface.Regular parameter project := by
  intro x
  exact ⟨continuous_fst.continuousAt,(first.analyticAt _).congr (project_eq x.2 x).symm⟩

theorem family :
    IsComplexManifold surface.object ∧ IsComplexManifold parameter.object ∧
    IsProperMap project ∧ Surjective project ∧ surface.Regular parameter project :=
  ⟨surface.manifold,parameter.manifold,proper,onto,regular⟩

end ANNS.ChapterIII.EllipticVariation
