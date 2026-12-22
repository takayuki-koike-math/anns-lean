module

public import ANNS.ChapterIII.WeierstrassPlaneImmersion

/-! # ANNS v1.2 p.516. The holomorphic embedding of the torus as a plane cubic -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}


open ANNS.Projective ANNS.ChapterII ComplexTangent
open scoped LinearAlgebra.Projectivization
open FiberExpansion.Elliptic
open ProjectiveAtlas

theorem ratio_chart (z : ℂ) (j : Fin (2+1)) (i : Fin 2) :
    (fun v ↦ ((torusAtlas L).chart (project L z)).coord (affine (pivot j))
      (parametrization L) v i) =ᶠ[𝓝 (center L z)]
      (ratio L j i ∘ (fun v ↦ toPlane v - toPlane (center L z) + z)) := by
  filter_upwards [parameter_chart L z,(window L z).open_target.eventually_mem
    ((window L z).map_source (window_mem L z))] with v hv he
  change ratios (pivot j) (parametrization L ((window L z).symm v)) i =
    ratios (pivot j) (parametrization L (project L (toPlane v - toPlane (center L z) + z))) i
  rw [← hv,Function.comp_apply,parameter_project L z ((window L z).map_target he)]

theorem param_immersion : (torusAtlas L).Immersion (standard 2) (parametrization L) := by
  intro p
  obtain ⟨z,rfl,hz⟩ := representative L p
  obtain ⟨j,i,d,hj,hd,he⟩ := unramified L hz
  have hs := (torusAtlas L).admits_chart (project L z)
  have ht := standard_chart j
  have hm := (torusAtlas L).mem (project L z)
  have hr := param_regular L (project L z)
  apply (Atlas.immersionAt_iff hr hs ht hm hj).mpr
  let F : H 1 → H 2 := ((torusAtlas L).chart (project L z)).coord (affine (pivot j))
    (parametrization L)
  let T : H 1 → ℂ := fun v ↦ toPlane v - toPlane (center L z) + z
  let D : H 2 →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hF : DifferentiableAt ℂ F (center L z) :=
    ((Atlas.coordinates hs ht hm hj).mp hr).2.differentiableAt
  have hT : HasFDerivAt T toPlane.toContinuousLinearMap (center L z) :=
    ((toPlane.hasFDerivAt).sub_const _).add_const _
  have hR : HasDerivAt (ratio L j i) d (T (center L z)) := by simpa [T] using he
  have eq := ((D.hasFDerivAt).comp _ hF.hasFDerivAt).unique
    ((hR.hasFDerivAt.comp _ hT).congr_of_eventuallyEq (ratio_chart L z j i))
  change Function.Injective (fderiv ℂ F (center L z))
  intro v w h
  have h' : (D.comp (fderiv ℂ F (center L z))) v =
      (D.comp (fderiv ℂ F (center L z))) w := congrArg D h
  rw [eq] at h'
  change toPlane v * d = toPlane w * d at h'
  exact toPlane.injective (mul_right_cancel₀ hd h')

theorem param_embedding :
    (torusAtlas L).ProperEmbedding (standard 2) (parametrization L) := by
  let : CompactSpace (Torus L) := FiberExpansion.Elliptic.compact L.lattice
  have h := (param_regular L).continuous
  exact ⟨⟨param_immersion L,(h.isClosedEmbedding (param_injective L)).isEmbedding⟩,
    h.isProperMap⟩

/-- The elliptic case of the embedding in the proof of III.2.177 (p.516). -/
theorem cubic_embedding :
    (torusAtlas L).ProperEmbedding (standard 2) (parametrization L) ∧
      range (parametrization L) = cubic L :=
  ⟨param_embedding L,param_image L⟩

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
