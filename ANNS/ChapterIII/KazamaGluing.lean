module

public import ANNS.ChapterIII.KazamaSectionOverlap

/-! # ANNS III.2.199. Gluing of sections and the kernel of the differential on the two charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)

def pairMap (U : Opens ℂ) : O A hu (domain A hu U) →ₗ[ℂ] chartPair A hu U :=
  ((SectionTopology.res (X:=base A hu) (SheafOfModules.unit (base A hu).R) le_sup_left) :
    O A hu (domain A hu U) →ₗ[ℂ] O A hu (firstRegion A hu U)).prod
    ((SectionTopology.res (X:=base A hu) (SheafOfModules.unit (base A hu).R) le_sup_right) :
      O A hu (domain A hu U) →ₗ[ℂ] O A hu (secondRegion A hu U))

theorem first_value (t : O A hu (domain A hu U)) (x : firstRegion A hu U) :
    pointValue A hu (pairMap A hu U t).1 x = pointValue A hu t ⟨x.val,Or.inl x.property⟩ := rfl

theorem second_value (t : O A hu (domain A hu U)) (x : secondRegion A hu U) :
    pointValue A hu (pairMap A hu U t).2 x = pointValue A hu t ⟨x.val,Or.inr x.property⟩ := rfl

theorem pair_inj (U : Opens ℂ) : Injective (pairMap A hu U) := by
  intro f g h
  apply extO
  rintro ⟨x,hx|hx⟩
  · exact congrArg (fun y : chartPair A hu U => pointValue A hu y.1 ⟨x,hx⟩) h
  exact congrArg (fun y : chartPair A hu U => pointValue A hu y.2 ⟨x,hx⟩) h

theorem pair_matches (t : O A hu (domain A hu U)) :
    boundary A hu U (pairMap A hu U t) = 0 := by
  apply extO
  intro x
  rw [boundary_value,first_value,second_value,sub_self]
  rfl

def localGlue (f : chartPair A hu U) (x : Total A hu) : ℂ :=
  if x ∈ firstRegion A hu U then Atlas.extend (asRing A hu f.1) x
    else Atlas.extend (asRing A hu f.2) x

theorem localGlue_first (f : chartPair A hu U) {v : Total A hu} (h : v ∈ firstRegion A hu U) :
    localGlue A hu f v = Atlas.extend (asRing A hu f.1) v := ite_eq_left h

theorem localGlue_second (f : chartPair A hu U) (e : boundary A hu U f = 0)
    {v : Total A hu} (h : v ∈ secondRegion A hu U) :
    localGlue A hu f v = Atlas.extend (asRing A hu f.2) v := by
  by_cases k : v ∈ firstRegion A hu U
  · rw [localGlue_first A hu f k]
    have u := boundary_value A hu f ⟨v,k,h⟩
    rw [e] at u
    exact (Atlas.extend_eq (asRing A hu f.1) ⟨v,k⟩).trans
      ((sub_eq_zero.mp u.symm).symm.trans (Atlas.extend_eq (asRing A hu f.2) ⟨v,h⟩).symm)
  exact ite_eq_right k

theorem glue_regular (f : chartPair A hu U) (e : boundary A hu U f = 0) :
    ∀ v ∈ domain A hu U,(atlas A hu).Good (localGlue A hu f) v := by
  rintro v (h|h)
  · apply (Atlas.extend_good (asRing A hu f.1) h).congr
    filter_upwards [(firstRegion A hu U).isOpen.eventually_mem h] with x hx
    exact (localGlue_first A hu f hx).symm
  apply (Atlas.extend_good (asRing A hu f.2) h).congr
  filter_upwards [(secondRegion A hu U).isOpen.eventually_mem h] with x hx
  exact (localGlue_second A hu f e hx).symm

theorem glue_pair (f : chartPair A hu U) (e : boundary A hu U f = 0) :
    ∃ t, pairMap A hu U t = f := by
  let t : O A hu (domain A hu U) := (atlas A hu).ofGood _ _ (glue_regular A hu f e)
  refine ⟨t,Prod.ext (extO A hu ?_) (extO A hu ?_)⟩
  · intro v
    exact (localGlue_first A hu f v.property).trans (Atlas.extend_eq _ v)
  intro v
  exact (localGlue_second A hu f e v.property).trans (Atlas.extend_eq _ v)

theorem into_kernel (s : O A hu (domain A hu U)) :
    differential A (c hu) (pieces A hu U (pairMap A hu U s)) = 0 := by
  rw [← boundary_chart,pair_matches,map_zero]

def toCycles : O A hu (domain A hu U) →ₗ[ℂ] H0 A (c hu) :=
  ((pieces A hu U).toLinearMap.comp (pairMap A hu U)).codRestrict _ (into_kernel A hu c)

theorem toCycles_bijective : Bijective (toCycles A hu c) := by
  refine ⟨fun _ _ h => pair_inj A hu U ((pieces A hu U).injective
    (congrArg Subtype.val h)),?_⟩
  intro g
  obtain ⟨f,hf⟩ := (pieces A hu U).surjective g.val
  have k : boundary A hu U f = 0 := by
    apply overlap_inj A hu c
    rw [boundary_chart,hf,map_zero]
    exact g.property
  obtain ⟨s,rfl⟩ := glue_pair A hu f k
  exact ⟨s,Subtype.ext hf⟩

def cycles : O A hu (domain A hu U) ≃ₗ[ℂ] H0 A (c hu) :=
  LinearEquiv.ofBijective _ (toCycles_bijective A hu c)

end ANNS.ChapterIII.Kazama.Suspension

