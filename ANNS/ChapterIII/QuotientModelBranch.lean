module

public import ANNS.ChapterIII.QuotientModelChart

/-! # Local inverses into any prescribed open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


theorem branch (e : IsLocalHomeomorph m) {x : X} (hx : x ∈ U) :
    ∃ V : Opens Y, m x ∈ V ∧ ∃ s : Inverse m V, ∀ z, s.back z ∈ U := by
  let r := e.localInverseAt x
  let V : Opens Y := ⟨r.source ∩ r ⁻¹' U,r.isOpen_inter_preimage U.isOpen⟩
  have h : m x ∈ r.source := e.apply_self_mem_localInverseAt_source
  have hi (y : V) : y.val ∈ r.source := y.property.1
  let b : C(↥V,X) := ⟨fun y => r y,
    r.continuousOn.comp_continuous continuous_subtypeVal hi⟩
  have hb (y : V) : m (b y) = y.val := e.apply_localInverseAt_of_mem (x:=x) (hi y)
  have he : r (m x) = x := e.localInverseAt_apply_self
  exact ⟨V,⟨h,show r (m x) ∈ U by rw [he]; exact hx⟩,⟨b,hb⟩,fun z => z.property.2⟩

end ANNS.ChapterIII.SteinCover.QuotientModel
