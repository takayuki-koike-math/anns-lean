module

public import ANNS.ChapterIII.VelocityCharts
public import ANNS.ChapterIII.TangentEigenspaces

/-! # ANNS III.2, (139). The intrinsic endomorphism of the real tangent bundle -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open Complexification Complex
open scoped TensorProduct

def complexStructure (h : A.Pure n) :
    letI := h.charted
    ∀ p : X, Module.End ℝ (TangentSpace 𝓘(ℝ,H n) p) :=
  letI := h.charted
  fun p ↦ rotation (tangentSpaceCastModel 𝓘(ℝ,H n) p).toLinearEquiv

theorem J_square :
    letI := h.charted
    ∀ (p : X) (v : TangentSpace 𝓘(ℝ,H n) p),
      h.complexStructure p (h.complexStructure p v) = -v :=
  letI := h.charted
  fun p ↦ rotation_square (tangentSpaceCastModel 𝓘(ℝ,H n) p).toLinearEquiv

theorem J_in_frame (p z : X) (hz : z ∈ (h.coord p).source) :
    letI := h.charted
    letI := h.real 1
    ∀ v : TangentSpace 𝓘(ℝ,H n) z,
      tangentCoordChange 𝓘(ℝ,H n) z p z (h.complexStructure z v) =
        I • tangentCoordChange 𝓘(ℝ,H n) z p z v := by
  let := h.charted
  let := h.real 1
  intro v
  rw [h.real_velocity (p := z) (q := p) ⟨h.mem _,hz⟩]
  exact map_smul (h.velocity z p z) I (tangentSpaceCastModel 𝓘(ℝ,H n) z v)

theorem J_coordinates (p z : X) (hz : z ∈ (h.coord p).source) :
    letI := h.charted
    letI := h.real 1
    ∀ v : TangentSpace 𝓘(ℝ,H n) z,
      (trivializationAt (H n) (TangentSpace 𝓘(ℝ,H n)) p ⟨z,h.complexStructure z v⟩).2 =
        I • (trivializationAt (H n) (TangentSpace 𝓘(ℝ,H n)) p ⟨z,v⟩).2 :=
  h.J_in_frame p z hz

theorem formula_139 (p : X) :
    letI := h.charted
    let D := (h.complexStructure p).baseChange ℂ
    IsCompl (Module.End.eigenspace D I) (Module.End.eigenspace D (-I)) ∧
      Module.finrank ℂ (Module.End.eigenspace D I) = n ∧
      Module.finrank ℂ (Module.End.eigenspace D (-I)) = n := by
  let := h.charted
  let e := (tangentSpaceCastModel 𝓘(ℝ,H n) p).toLinearEquiv
  exact ⟨splitting e,rank e⟩

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
