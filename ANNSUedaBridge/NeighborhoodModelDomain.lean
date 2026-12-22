module

public import ANNSUedaBridge.NeighborhoodModelRepresentative

/-! # ANNS IV.1.1–6. The domain of a composite analytic germ -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

namespace Rep

variable (f : Rep A B)

/-- The relative inverse image, viewed as an open of the ambient source. -/
def before (V : Opens B.X.space) : Opens A.X.space :=
  ⟨Subtype.val '' (f.map.val.base ⁻¹' (V : Set B.X.space)),
    f.dom.isOpen.isOpenMap_subtypeVal _ (V.isOpen.preimage f.map.val.base.hom.continuous)⟩

theorem mem_before (V : Opens B.X.space) (x : A.X.space) :
    x ∈ f.before V ↔ ∃ h : x ∈ f.dom, f.map.val.base ⟨x,h⟩ ∈ V := by
  constructor
  · rintro ⟨⟨y,h⟩,k,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨x,h⟩,k,rfl⟩

theorem before_le (V : Opens B.X.space) : f.before V ≤ f.dom := by
  intro x hx
  exact ((f.mem_before V x).mp hx).choose

theorem before_covers {V : Opens B.X.space} (h : B.support ⊆ V) :
    A.support ⊆ f.before V :=
  fun x hx => (f.mem_before V x).mpr ⟨f.covers hx,h (f.lemma_1_4_point x hx)⟩

theorem acts_inside_iff {V : Opens B.X.space} {a : T ⟶ A.X} (h : Inside a f.dom) :
    Inside (f.acts a h) V ↔ Inside a (f.before V) := by
  apply forall_congr'
  intro p
  rw [acts_base,mem_before]
  exact ⟨fun hp => ⟨h p,hp⟩,fun ⟨_,hp⟩ => hp⟩

theorem acts_inside {V : Opens B.X.space} {a : T ⟶ A.X} (h : Inside a (f.before V)) :
    Inside (f.acts a (h.smaller (f.before_le V))) V :=
  (f.acts_inside_iff _).mpr h

theorem acts_pre_into {U : Opens A.X.space} (h : U ≤ f.dom) (a : T ⟶ A.X)
    (k : Inside a U) :
    into a k ≫ f.acts (A.X.inclusion U) (inside_inclusion h) = f.acts a (k.smaller h) := by
  rw [← acts_pre]
  exact f.acts_congr _ _ (into_comp a k)

end Rep

end ANM
end
end ANNS.ChapterIV