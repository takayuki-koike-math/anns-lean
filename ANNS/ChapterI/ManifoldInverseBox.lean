module

public import ANNS.ChapterI.ManifoldRegularPoint
public import ANNS.ChapterI.SmoothLocalInverse

/-! # I.8.7. An actual inverse chart at a regular point of equal dimension. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.Ehresmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
variable {f : M → N}

open ManifoldRegularPoint

def Box (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M] [ChartedSpace F N]
    (f : M → N) (x : M) : Prop :=
  ∃ A : OpenPartialHomeomorph M N, x ∈ A.source ∧ EqOn A f A.source ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f A.source ∧
    ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ A.symm A.target

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem Box.eventually {x : M} (h : Box E F f x) : ∀ᶠ y in 𝓝 x,Box E F f y := by
  obtain ⟨A,hx,he,hf,hg⟩ := h
  exact (A.open_source.eventually_mem hx).mono fun y hy ↦ ⟨A,hy,he,hf,hg⟩

theorem inverse_box {U : Set M} (hu : IsOpen U) (hf : ContMDiffOn J L ∞ f U)
    {x : M} (hx : x ∈ U) (hr : Surjective (mfderiv J L f x))
    (he : Module.finrank ℝ E=Module.finrank ℝ F) : Box E F f x := by
  let := FiniteDimensional.completeSpace ℝ E
  let C := chartAt E x
  let D := chartAt F (f x)
  let a := expression (E:=E) (F:=F) f x
  let P := C.target ∩ C.symm ⁻¹' (U ∩ f ⁻¹' D.source)
  have hP : IsOpen P := C.isOpen_inter_preimage_symm
    (hf.continuousOn.isOpen_inter_preimage hu D.open_source)
  have hp : C x ∈ P := by
    refine ⟨C.map_source (mem_chart_source E x),?_⟩
    change C.symm (C x) ∈ U ∩ f ⁻¹' D.source
    rw [C.left_inv (mem_chart_source E x)]
    exact ⟨hx,mem_chart_source F _⟩
  have ha : ContDiffOn ℝ ∞ a P := by
    apply ContMDiffOn.contDiffOn
    exact contMDiffOn_chart.comp (hf.comp (contMDiffOn_chart_symm.mono
      (fun _ h ↦ h.1)) (fun _ h ↦ h.2.1)) (fun _ h ↦ h.2.2)
  have hs : Surjective (fderiv ℝ a (C x)) := by
    rw [((hf.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp)).mfderiv] at hr
    intro w
    obtain ⟨v,hv⟩ := hr ((tangentSpaceCastModel L (f x)).symm w)
    refine ⟨tangentSpaceCastModel J x v,?_⟩
    have h := congrArg (tangentSpaceCastModel L (f x)) hv
    simpa only [a,C,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,expression,writtenInExtChartAt,mfld_simps,
      fderivWithin_univ] using h
  have hi : (fderiv ℝ a (C x)).IsInvertible := by
    have hb : Bijective (fderiv ℝ a (C x)).toLinearMap :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs,hs⟩
    exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩
  obtain ⟨H,hH,hHP,hHa,_,hHi⟩ := SmoothLocalInverse.exists_coordinates hP ha hp hi
  let A := (C.trans H).trans D.symm
  have ht {z} (hz : z ∈ (C.trans H).source) : z ∈ U ∩ f ⁻¹' D.source := by
    have h := (hHP hz.2).2
    change C.symm (C z) ∈ U ∩ f ⁻¹' D.source at h
    rwa [C.left_inv hz.1] at h
  have hx' : x ∈ A.source := by
    refine ⟨⟨mem_chart_source E x,hH⟩,?_⟩
    change H (C x) ∈ D.target
    rw [hHa]
    rw [show a (C x)=D (f x) from expression_base f x]
    exact D.map_source (mem_chart_source F _)
  refine ⟨A,hx',?_,hf.mono (fun _ h ↦ (ht h.1).1),?_⟩
  · intro z hz
    change D.symm (H (C z))=f z
    rw [hHa]
    change D.symm (D (f (C.symm (C z))))=_
    rw [C.left_inv hz.1.1,D.left_inv (ht hz.1).2]
  exact contMDiffOn_chart_symm.comp
    (hHi.contMDiffOn.comp (contMDiffOn_chart.mono (fun _ h ↦ h.1))
      (fun _ h ↦ h.2.1)) (fun _ h ↦ h.2.2)

end ANNS.Ehresmann
