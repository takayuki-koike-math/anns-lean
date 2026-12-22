module

public import ANNSUedaBridge.PanelComparison
public import ANNSUedaBridge.AmbientSheaves
public import ANNSUedaBridge.GermFrames

/-! # ANNS IV.1.40. Local primitives provided by vanishing on individual patches. -/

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

open Functions
open ANNS.ChapterII.OrderedCech
namespace Panels
variable {D E : Panels C} {W : Opens X}

/-- The same panels viewed along a different subset. -/
def along (D : Panels C) (Y : Set X) (h : Y ⊆ (iSup D.patch : Opens X)) :
    Panels Y where
  size := D.size
  patch := D.patch
  small := D.small
  covers _ hy := Opens.mem_iSup.mp (h hy)

def onSet (u : D.cycles) (Y : Set X) (h : Y ⊆ (iSup D.patch : Opens X)) :
    (D.along Y h).cycles := u

abbrev germAt (b : (holomorphic X).group W) (x : X) (h : x ∈ W) : Stalk x :=
  b.val ⟨x,h⟩

/-- A single local solution on W, given on the intersections with old patches. -/
structure Primitive (u : D.cycles) (W : Opens X) where
  inside : W ≤ iSup D.patch
  get : ∀ i,(holomorphic X).group (D.patch i ⊓ W)
  relation : ∀ i j x (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) (h : x ∈ W),
    germAt (get i) x ⟨hi,h⟩ = stalk (u.val i j) x ⟨hi,hj⟩ + germAt (get j) x ⟨hj,h⟩

def AcyclicOne (W : Opens X) : Prop :=
  ∀ z : (convergent (W : Set X)).HOne,z = 0

theorem primitive_of_acyclic (u : D.cycles) (hw : W ≤ iSup D.patch)
    (hv : AcyclicOne W) : Nonempty (Primitive u W) := by
  let F := D.along W hw
  let c := F.analytic (onSet u W hw)
  obtain ⟨b,hb⟩ := c.zero_iff_glues.mp (hv _)
  let v (i : Fin D.size) : (holomorphic X).group (D.patch i ⊓ W) :=
    ⟨fun x => (b i).val ⟨⟨x.val,x.property.2⟩,x.property.1⟩,by
      intro x
      obtain ⟨Y,ho,hp,f,hf,he⟩ :=
        (show Regular Subtype.val (b i).val from (b i).property)
          ⟨⟨x.val,x.property.2⟩,x.property.1⟩
      exact ⟨Y,ho,hp,f,hf,fun y hy => he ⟨⟨y.val,y.property.2⟩,y.property.1⟩ hy⟩⟩
  exact ⟨⟨hw,v,fun i j x hi hj h => hb i j ⟨x,h⟩ hi hj⟩⟩

end Panels

end
end ANNS.ChapterIV.JetTopology
