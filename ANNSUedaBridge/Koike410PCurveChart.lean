module

public import ANNSUedaBridge.Koike410PBidisc

/-! # ANNS V.4.10. Base curve parameters times the identity in the fiber -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

namespace PlaneModel

variable (b : A.Pure 1)

def parameter (x : X) : OpenPartialHomeomorph X ℂ :=
  (b.coord x).transHomeomorph lineHomeo.symm

theorem parameter_mem (x : X) : x ∈ (parameter b x).source := b.mem x

theorem parameter_forward {u : X} (hu : u ∈ (parameter b x).source) :
    A.RegularAt line (parameter b x) u := by
  have a : A.Good (b.coord x) u :=
    good_chart (b.admitted x) hu
  have k : AnalyticAt ℂ lineHomeo.symm (b.coord x u) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _
  exact line_iff.mpr (a.postcomp k)

theorem parameter_backward {v : ℂ} (hv : v ∈ (parameter b x).target) :
    line.RegularAt A (parameter b x).symm v := by
  have ha' : AnalyticAt ℂ ((b.coord x) ∘ (parameter b x).symm) v := by
    apply (line_map v).congr
    filter_upwards [(parameter b x).open_target.mem_nhds hv] with z hz
    exact ((b.coord x).right_inv (show lineHomeo z ∈ (b.coord x).target from hz)).symm
  have ha : line.Good ((b.coord x) ∘ (parameter b x).symm) v :=
    ha'.comp (show AnalyticAt ℂ lineHomeo.symm (lineHomeo v) from
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _)
  rw [regularAt_iff (b.admitted x) (show (parameter b x).symm v ∈ (b.coord x).source from
    (parameter b x).map_target hv)]
  refine ⟨(parameter b x).symm.continuousAt hv,fun i => ?_⟩
  exact ha.postcomp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) i).analyticAt _)

def pair (x : X) : OpenPartialHomeomorph (X × ℂ) (ℂ × ℂ) :=
  (parameter b x).prod (OpenPartialHomeomorph.refl ℂ)

theorem pair_mem (x : X) (w : ℂ) : (x,w) ∈ (pair b x).source :=
  ⟨parameter_mem b x,trivial⟩

theorem pair_admitted (x : X) : Admitted (A.prod line) (pair b x) := by
  constructor
  · intro p hp
    exact ((parameter_forward b (x := x) hp.1).comp (Atlas.fst A line p)).pair (Atlas.snd A line p)
  intro p hp
  exact ((parameter_backward b (x := x) hp.1).comp (Atlas.fst line line p)).pair
    (Atlas.snd line line p)

include b in
theorem product_cover : Covered (A.prod line) :=
  fun p => ⟨pair b p.1,pair_admitted b _,pair_mem b p.1 p.2⟩

end PlaneModel

end Projective

end
end ANNS.ChapterV.Affine
