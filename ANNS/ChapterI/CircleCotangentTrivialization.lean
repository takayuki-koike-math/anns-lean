module

public import ANNS.ChapterI.CircleCotangent
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # The native cotangent bundle of the circle is smoothly trivial

This is a diffeomorphism of mathlib's actual cotangent total space with
the circle times R. Its fiber coordinate is evaluation on d/dtheta.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CircleStandard

variable (T : ℝ) [Fact (0 < T)]

abbrev Cotangent := CotangentCoordinates.RealSpace (E := Fin 1 → ℝ) (M := AddCircle T)

def cotangentEquiv : Cotangent T ≃ AddCircle T × ℝ where
  toFun p := (p.proj,cotangentCoordinate T p.proj p.snd)
  invFun q := ⟨q.1,(cotangentCoordinate T q.1).symm q.2⟩
  left_inv p := by cases p; simp
  right_inv q := by cases q; simp

theorem cotangent_native_coordinates (a : AddCircle T) (p : Cotangent T)
    (hp : p.proj ∈ (chartAt (Fin 1 → ℝ) a).source) :
    (trivializationAt ((Fin 1 → ℝ) →L[ℝ] ℝ)
      (CotangentCoordinates.RealFiber (E := Fin 1 → ℝ) (M := AddCircle T)) a p).2=
        p.snd.comp ((covering T).tangentFrame p.proj).toContinuousLinearMap := by
  simp only [hom_trivializationAt,Trivialization.continuousLinearMap_apply,
    Trivial.fiberBundle_trivializationAt',Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp]
  rw [tangentFrame_symmL T a p.proj hp]

theorem cotangentEquiv_contMDiff :
    ContMDiff (𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ,(Fin 1 → ℝ) →L[ℝ] ℝ))
      (𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ)) ∞ (cotangentEquiv T) := by
  intro p
  let I := 𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ,(Fin 1 → ℝ) →L[ℝ] ℝ)
  have hb : ContMDiffAt I 𝓘(ℝ,Fin 1 → ℝ) ∞ (fun q : Cotangent T ↦ q.proj) p :=
    Bundle.contMDiffAt_proj _
  have h := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt I I ∞ (id : Cotangent T → _) p)).2
  have he := h.clm_apply (contMDiffAt_const (c := coordinate.symm 1))
  apply hb.prodMk
  apply he.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds
    ((chartAt (Fin 1 → ℝ) p.proj).open_source.mem_nhds (mem_chart_source _ _))] with q hq
  change cotangentCoordinate T q.proj q.snd=_
  exact (congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ ↦ L (coordinate.symm 1))
    (cotangent_native_coordinates T p.proj q hq)).symm

theorem cotangentEquiv_symm_contMDiff :
    ContMDiff (𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ))
      (𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ,(Fin 1 → ℝ) →L[ℝ] ℝ)) ∞ (cotangentEquiv T).symm := by
  intro p
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_fst,?_⟩
  let L : ℝ →L[ℝ] ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ coordinate.toContinuousLinearMap
  have hs : ContMDiffAt (𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (Prod.snd : AddCircle T × ℝ → ℝ) p := contMDiffAt_snd
  have h := L.contMDiff.contMDiffAt.comp p hs
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((chartAt (Fin 1 → ℝ) p.1).open_source.mem_nhds (mem_chart_source _ _))] with q hq
  calc
    _ = ((cotangentEquiv T).symm q).snd.comp
        ((covering T).tangentFrame q.1).toContinuousLinearMap :=
      cotangent_native_coordinates T p.1 ((cotangentEquiv T).symm q) hq
    _ = _ := ?_
  apply ContinuousLinearMap.ext
  intro v
  change (cotangentCoordinate T q.1).symm q.2 ((covering T).tangentFrame q.1 v)=_
  change coordinate (((covering T).tangentFrame q.1).symm ((covering T).tangentFrame q.1 v))*q.2=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change coordinate v*q.2=q.2*coordinate v
  exact mul_comm _ _

def cotangentDiffeomorph : Cotangent T ≃ₘ^∞⟮
    𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ,(Fin 1 → ℝ) →L[ℝ] ℝ),
    𝓘(ℝ,Fin 1 → ℝ).prod 𝓘(ℝ)⟯ AddCircle T × ℝ where
  toEquiv := cotangentEquiv T
  contMDiff_toFun := cotangentEquiv_contMDiff T
  contMDiff_invFun := cotangentEquiv_symm_contMDiff T

end ANNS.CircleStandard
