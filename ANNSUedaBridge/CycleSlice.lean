module

public import ANNSUedaBridge.CycleChangeCover
public import ANNSUedaBridge.PatchStein

/-! # ANNS IV.1.39–41. Local solutions by restricting a general cohomology class to an acyclic open. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions

namespace Panels
namespace Slice
variable {I : Type} {T : I → Opens C} (c : Cycle (convergent C) T)
variable {W : Set X}

/-- Restrict a possibly infinite open covering to a subset of the center. -/
def cover (h : (W : Set X) ⊆ C) (T : I → Opens C) (i : I) : Opens W :=
  ⟨inclusion h ⁻¹' (T i : Set C),(T i).isOpen.preimage (continuous_subtypeVal.subtype_mk _)⟩

def inside (h : (W : Set X) ⊆ C) : Cycle (convergent (W : Set X)) (cover h T) where
  total := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr (c.covers (inclusion h x))
  val i j p hi hj := c.val i j (inclusion h p) hi hj
  regular i j := by
    let r (x : ↥(cover h T i ⊓ cover h T j : Opens W)) : ↥(T i ⊓ T j : Opens C) :=
      ⟨inclusion h x.val,x.property⟩
    intro p
    obtain ⟨Y,ho,hp,f,hf,he⟩ := (c.regular i j) (r p)
    exact ⟨Y,ho,hp,f,hf,fun q => he (r q)⟩
  add i j k p hi hj hk := c.add i j k (inclusion h p) hi hj hk

theorem solve {W : Opens X} (h : (W : Set X) ⊆ C) (ha : AcyclicOne W)
    (A : Opens C) (ha' : ∀ p : C,p ∈ A ↔ p.val ∈ W) :
    Nonempty (Cycle.Solution c A) := by
  obtain ⟨b,hb⟩ := (inside c h).zero_iff_glues.mp (ha _)
  let r (i : I) (p : ↥(T i ⊓ A : Opens C)) : cover h T i :=
    ⟨⟨p.val.val,(ha' p.val).mp p.property.2⟩,p.property.1⟩
  refine ⟨⟨fun i => ⟨fun p => (b i).val (r i p),?_⟩,?_⟩⟩
  · intro p
    obtain ⟨Y,ho,hp,f,hf,he⟩ :=
      (show Regular Subtype.val (b i).val from (b i).property) (r i p)
    exact ⟨Y,ho,hp,f,hf,fun q => he (r i q)⟩
  intro i j p hi hj hp
  exact hb i j ⟨p.val,(ha' p).mp hp⟩ hi hj

end Slice
end Panels

end
end ANNS.ChapterIV.JetTopology
