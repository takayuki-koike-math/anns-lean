module

public import ANNS.ChapterIII.DolbeaultScalarChart
public import ANNS.ChapterIII.DolbeaultLinearSheaves

/-! # ANNS III.2.114. Smooth weights on the two complexes of II.3.65 -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

variable (b : A.Pure n)

def weightK (p q : ℕ) :
    letI := b.charted
    Weights (H n) (X := TopCat.of X) (Kforms P p q) := by
  letI := b.charted
  exact {
    glues := K_glues P p q
    act := fun U f ↦ (global_weight P b f).scaleCurrent U p q
    congr := fun U f g h S ↦ CurrentForm.ext fun a ha i ↦ a.current_scale_eq
      (global_weight P b f) (global_weight P b g) (h.mono ha) ((S : P.CurrentForm U p q).val ⟨a,ha⟩ i)
    add := fun U f g S ↦ CurrentForm.ext fun a ha i ↦ a.current_scale_add
      (global_weight P b f) (global_weight P b g) (global_weight P b (f+g)) (fun _ ↦ rfl) ((S : P.CurrentForm U p q).val ⟨a,ha⟩ i)
    mul := fun U f g S ↦ CurrentForm.ext fun a ha i ↦ a.current_scale_mul
      (global_weight P b f) (global_weight P b g) (global_weight P b (f*g)) (fun _ ↦ rfl) ((S : P.CurrentForm U p q).val ⟨a,ha⟩ i)
    const := fun U z S ↦ CurrentForm.ext fun a ha i ↦ a.current_scale_const
      (global_weight P b (LocalDeRham.constant _ _ z)) z (fun _ ↦ rfl) ((S : P.CurrentForm U p q).val ⟨a,ha⟩ i)
    natural := fun _ _ _ ↦ rfl }

def weightA (p q : ℕ) :
    letI := b.charted
    Weights (H n) (X := TopCat.of X) (Aforms P p q) := by
  letI := b.charted
  refine { glues := A_glues P p q
           act := fun U f ↦ (global_weight P b f).scaleForm U p q
           congr := ?_
           add := ?_
           mul := ?_
           const := ?_
           natural := fun _ _ _ ↦ rfl }
  · intro U f g h S
    apply P.embedForm_injective U p q
    erw [SmoothOn.embedForm_scale,SmoothOn.embedForm_scale]
    exact (weightK P b p q).congr U f g h (P.embedForm U p q S)
  · intro U f g S
    apply P.embedForm_injective U p q
    erw [map_add,SmoothOn.embedForm_scale,SmoothOn.embedForm_scale,SmoothOn.embedForm_scale]
    exact (weightK P b p q).add U f g (P.embedForm U p q S)
  · intro U f g S
    apply P.embedForm_injective U p q
    erw [SmoothOn.embedForm_scale,SmoothOn.embedForm_scale,SmoothOn.embedForm_scale]
    exact (weightK P b p q).mul U f g (P.embedForm U p q S)
  · intro U z S
    apply P.embedForm_injective U p q
    erw [map_smul,SmoothOn.embedForm_scale]
    exact (weightK P b p q).const U z (P.embedForm U p q S)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
