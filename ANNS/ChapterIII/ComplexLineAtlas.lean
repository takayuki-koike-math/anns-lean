module

public import ANNS.ChapterIII.ManifoldMaps

/-! # ANNS III.2.2. Global sections and holomorphic maps to the complex line -/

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

def lineHomeo : ℂ ≃ₜ H 1 where
  toFun z := fun _ ↦ z
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := funext fun i ↦ congrArg z (Subsingleton.elim 0 i)
  continuous_toFun := continuous_pi fun _ ↦ continuous_id
  continuous_invFun := continuous_apply _

def line : Atlas ℂ where
  chart _ := ⟨1,lineHomeo.toOpenPartialHomeomorph⟩
  mem _ := mem_univ _
  transition _ _ _ hx _ := Chart.identity hx

theorem line_pure : line.Pure 1 := fun _ ↦ rfl

theorem line_iff : A.RegularAt line f x ↔ A.Good f x := by
  rw [regularAt_iff (line.admits_chart (f x)) (line.mem (f x))]
  exact ⟨fun h ↦ h.2 (0 : Fin 1),fun h ↦ ⟨h.continuousAt,fun _ ↦ h⟩⟩

theorem line_good {u : ℂ → ℂ} {p : ℂ} : line.Good u p ↔ AnalyticAt ℂ u p := by
  constructor
  · intro h
    have ht : AnalyticAt ℂ (u ∘ lineHomeo.symm) (lineHomeo p) := h
    have hc : AnalyticAt ℂ lineHomeo p :=
      (analyticAt_pi_iff (f := fun _ : Fin 1 ↦ (id : ℂ → ℂ))).mpr fun _ ↦ analyticAt_id
    exact ht.comp hc
  · intro h
    have hp : AnalyticAt ℂ lineHomeo.symm (lineHomeo p) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt _
    exact AnalyticAt.comp (g := u) h hp

def globalSections (A : Atlas X) : A.Ring ⊤ ≃ {f : X → ℂ // A.Regular line f} where
  toFun s := ⟨fun x ↦ s.val ⟨x,trivial⟩,fun _ ↦ line_iff.mpr (section_good s (fun _ ↦ rfl) trivial)⟩
  invFun f := ofGood A ⊤ f.val (fun z _ ↦ line_iff.mp (f.property z))
  left_inv _ := rfl
  right_inv _ := rfl

theorem globalSections_value (s : A.Ring ⊤) (z : X) :
    (globalSections A s).val z = A.object.value (U := ⊤) ⟨z,trivial⟩ s :=
  (value s ⟨z,trivial⟩).symm

end Atlas

end ANNS.ChapterIII.ComplexGeometry
