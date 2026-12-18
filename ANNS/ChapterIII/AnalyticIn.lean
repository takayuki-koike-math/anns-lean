module

public import ANNS.ChapterIII.ManifoldQuotients

/-! # ANNS III.2.32. Local analytic equations on an open domain and inverse images -/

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
variable {U V W : Opens X} {S T : Set X}

def AnalyticIn (A : Atlas X) (D S : Set X) : Prop :=
  ∀ x ∈ D, ∃ U : Opens X, x ∈ U ∧ ∃ (r : ℕ) (s : Fin r → A.Ring U),
    ∀ y : U, y.val ∈ S ↔ ∀ i, (s i).val y = 0

theorem analyticIn_univ : A.AnalyticIn Set.univ S ↔ A.AnalyticSubset S :=
  ⟨fun h x ↦ h x trivial,fun h x _ ↦ h x⟩

theorem analyticIn_open {D : Set X} (hD : IsOpen D) :
    A.AnalyticIn D S ↔ A.AnalyticIn D (S ∩ D) := by
  constructor
  · intro h p hp
    obtain ⟨U,hu,r,s,hs⟩ := h p hp
    let W : Opens X := U ⊓ ⟨D,hD⟩
    let i : W ⟶ U := homOfLE inf_le_left
    exact ⟨W,⟨hu,hp⟩,r,fun k ↦ A.object.space.presheaf.map i.op (s k),fun y ↦
      (and_iff_left y.property.2).trans (hs ⟨y.val,y.property.1⟩)⟩
  intro h p hp
  obtain ⟨U,hu,r,s,hs⟩ := h p hp
  let W : Opens X := U ⊓ ⟨D,hD⟩
  let i : W ⟶ U := homOfLE inf_le_left
  exact ⟨W,⟨hu,hp⟩,r,fun k ↦ A.object.space.presheaf.map i.op (s k),fun y ↦
    (and_iff_left y.property.2).symm.trans (hs ⟨y.val,y.property.1⟩)⟩

theorem analyticIn_preimage {D L : Set Y} (h : B.AnalyticIn D L) (hf : A.Regular B F) :
    A.AnalyticIn (F ⁻¹' D) (F ⁻¹' L) := by
  intro p hp
  obtain ⟨U,hu,r,s,hs⟩ := h (F p) hp
  let f := Atlas.morphism hf
  let W : Opens X := (Opens.map f.val.base).obj U
  refine ⟨W,hu,r,fun k ↦ f.val.c.app (op U) (s k),fun y ↦
    (hs ⟨F y.val,y.property⟩).trans ?_⟩
  exact forall_congr' fun k ↦ iff_of_eq (congrArg (· = 0) (Atlas.pullback f U (s k) y).symm)

theorem analytic_preimage {L : Set Y} (h : B.AnalyticSubset L) (hf : A.Regular B F) :
    A.AnalyticSubset (F ⁻¹' L) :=
  analyticIn_univ.mp (analyticIn_preimage (analyticIn_univ.mpr h) hf)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
