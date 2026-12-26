module

public import ANNSUedaBridge.Ueda81InternalHom

/-! # ANNS IV.8.1. Multiplication as a morphism of the two coefficient sheaves. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace Graded

variable {U V : Opens C}

theorem product_section (a : (degree C n).group V) (s : (degree C 0).group U)
    (h : U ≤ V) :
    (degree C (n+1)).pred (U := U)
      (fun p => (product (germAt a ⟨p.val,h p.property⟩) (germAt s p)).val) := by
  refine (degree_test _).mpr ⟨?_,fun _ => (product _ _).property⟩
  let ha : S V (n+1) := ⟨a.val,a.property.1⟩
  let hs : S U 1 := ⟨s.val,s.property.1⟩
  apply Infinitesimal.of_local
  intro p
  obtain ⟨r⟩ := ha.exists_nearRepresentative ⟨p.val,h p.property⟩
  obtain ⟨t⟩ := hs.exists_nearRepresentative p
  have ho := r.isOpen.inter t.isOpen
  have hf := (r.holomorphic.mono (show r.domain ∩ t.domain ⊆ r.domain from inter_subset_left)).mul
    (t.holomorphic.mono inter_subset_right)
  refine ⟨_,ho,_,hf,?_⟩
  have he : Continuous (fun q : U => (q.val : X)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  filter_upwards [he.continuousAt.eventually (ho.mem_nhds
    (show (p.val : X) ∈ _ from ⟨r.point_mem,t.point_mem⟩))] with q hq
  refine ⟨hq,?_⟩
  exact (product_value (germAt a ⟨q.val,h q.property⟩) (germAt s q) _ _
    (r.represents q.val ⟨q.val.property,hq.1⟩)
    (t.represents q.val ⟨q.val.property,hq.2⟩)).symm

def multiply (V : Opens C) (n : ℕ) :
    (degree C n).group V →+ (homSheaf C n).group V where
  toFun a := ⟨fun p => act (germAt a p),fun _ h s => product_section a s h⟩
  map_zero' := Subtype.ext (funext fun _ => act_zero)
  map_add' a b := Subtype.ext (funext fun p => act_add (germAt a p) (germAt b p))

def comparisonMap (C : Set X) (n : ℕ) :
    (degree C n).sheaf ⟶ (homSheaf C n).sheaf where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (multiply U.unop n)
    naturality := fun _ _ _ => rfl }

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
