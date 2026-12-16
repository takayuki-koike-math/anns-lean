module

public import ANNS.ChapterII.LocalDRSections

/-! # ANNS II.3.65, II.3.73. Identifying the augmented kernels using only a basis of sufficiently small opens. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}


namespace Diagram.Morphism
variable {D B : Diagram E X} (φ : D.Morphism B)

structure IdentifiesOn (U : Opens X) : Prop where
  inj : ∀ (s t : (D.P 0).obj U), (D.d 0).component U s = 0 → (D.d 0).component U t = 0 →
    (φ.f 0).component U s = (φ.f 0).component U t → s = t
  onto : ∀ (t : (B.P 0).obj U), (B.d 0).component U t = 0 →
    ∃ s, (D.d 0).component U s = 0 ∧ (φ.f 0).component U s = t

variable (h : ∀ (U : Opens X) (x : X), x ∈ U →
  ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ φ.IdentifiesOn V)

include h in
theorem injective_local (U : Opens X) (s t : (D.P 0).obj U)
    (hs : (D.d 0).component U s = 0) (ht : (D.d 0).component U t = 0)
    (he : (φ.f 0).component U s = (φ.f 0).component U t) : s = t := by
  apply (D.w 0).glues.ext
  intro x
  obtain ⟨V,hv,i,hV⟩ := h U x.val x.property
  refine ⟨V,hv,i,hV.inj _ _ ?_ ?_ ?_⟩
  · rw [(D.d 0).natural,hs,map_zero]
  · rw [(D.d 0).natural,ht,map_zero]
  · rw [(φ.f 0).natural,(φ.f 0).natural,he]

include h in
theorem identifies_of_local : φ.Identifies := by
  refine ⟨φ.injective_local h,?_⟩
  intro U t ht
  choose V hv i hV using fun x : U ↦ h U x.val x.property
  have hh (x : U) := (hV x).onto ((B.P 0).restriction _ U (i x) t) (by
    rw [(B.d 0).natural,ht,map_zero])
  choose s hs he using hh
  have comp (x y : U) :
      (D.P 0).restriction (V x ⊓ V y) _ inf_le_left (s x) =
        (D.P 0).restriction (V x ⊓ V y) _ inf_le_right (s y) := by
    apply φ.injective_local h
    · rw [(D.d 0).natural,hs,map_zero]
    · rw [(D.d 0).natural,hs,map_zero]
    · rw [(φ.f 0).natural,(φ.f 0).natural,he,he,(B.P 0).restriction_comp,
        (B.P 0).restriction_comp]
  obtain ⟨u,hu⟩ := (D.w 0).glues.glue V i
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩) s comp
  refine ⟨u,(D.w 1).glues.ext (fun x ↦ ⟨V x,hv x,i x,?_⟩),
    (B.w 0).glues.ext (fun x ↦ ⟨V x,hv x,i x,?_⟩)⟩
  · rw [← (D.d 0).natural,hu,hs,map_zero]
  · rw [← (φ.f 0).natural,hu,he]

end Diagram.Morphism

end ANNS.ChapterII.LocalDeRham
