module

public import ANNSUedaBridge.PatchPrimitive

/-! # ANNS IV.1.40. Differences of local solutions give holomorphic germs on double intersections. -/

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

namespace Primitive
variable {u : D.cycles} (p : Primitive u U) (q : Primitive u V)

def shiftVal (x : X) (h : x ∈ U) (k : x ∈ V) : Stalk x :=
  let a := Opens.mem_iSup.mp (p.inside h)
  germAt (q.get a.choose) x ⟨a.choose_spec,k⟩ - germAt (p.get a.choose) x ⟨a.choose_spec,h⟩

theorem shift_at (x : X) (h : x ∈ U) (k : x ∈ V)
    (i : Fin D.size) (hi : x ∈ D.patch i) :
    p.shiftVal q x h k =
      germAt (q.get i) x ⟨hi,k⟩ - germAt (p.get i) x ⟨hi,h⟩ := by
  let a := Opens.mem_iSup.mp (p.inside h)
  dsimp only [shiftVal]
  rw [q.relation a.choose i x a.choose_spec hi k,p.relation a.choose i x a.choose_spec hi h]
  abel

def shift : (holomorphic X).group (U ⊓ V) := by
  let b (x : ↥(U ⊓ V : Opens X)) := p.shiftVal q x.val x.property.1 x.property.2
  refine ⟨b,Regular.locality (IsInducing.id (X := X)) ?_⟩
  intro x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (p.inside x.property.1)
  let T := D.patch i ⊓ (U ⊓ V)
  have e : T ≤ U ⊓ V := inf_le_right
  have eu : T ≤ D.patch i ⊓ U := inf_le_inf_left _ inf_le_left
  have ev : T ≤ D.patch i ⊓ V := inf_le_inf_left _ inf_le_right
  refine ⟨T,⟨hi,x.property⟩,e,?_⟩
  have h := (show Regular id (q.get i).val from (q.get i).property).res ev
  have k := (show Regular id (p.get i).val from (p.get i).property).res eu
  have eq : (fun y : T => b ⟨y.val,e y.property⟩) =
      (fun y : T => (q.get i).val ⟨y.val,ev y.property⟩) +
      -(fun y : T => (p.get i).val ⟨y.val,eu y.property⟩) := by
    funext y
    exact (p.shift_at q y.val y.property.2.1 y.property.2.2 i y.property.1).trans (sub_eq_add_neg _ _)
  rw [eq]
  exact h.add k.neg

theorem shift_add (r : Primitive u W) (x : X) (hi : x ∈ U) (hj : x ∈ V) (hk : x ∈ W) :
    p.shiftVal q x hi hj + q.shiftVal r x hj hk = p.shiftVal r x hi hk := by
  obtain ⟨i,h⟩ := Opens.mem_iSup.mp (p.inside hi)
  rw [shift_at p q x hi hj i h,shift_at q r x hj hk i h,shift_at p r x hi hk i h]
  abel

end Primitive
end Panels

end
end ANNS.ChapterIV.JetTopology
