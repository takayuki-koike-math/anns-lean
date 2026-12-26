module

public import ANNSUedaBridge.PointedModelDefinition

/-! # ANNS IV.1.13. The ideal condition is exactly the pointed condition -/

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

namespace RedCpxSp

open ANM
variable {A B C : RedCpxSp} {x : A.X.space} {y : B.X.space} {z : C.X.space}

theorem point_covers {U : Opens A.X.space} :
    (A.atPoint x).support ⊆ U ↔ x ∈ U := by
  rw [point_support]
  exact singleton_subset_iff

theorem mem_point (x : A.X.space) : x ∈ (A.atPoint x).support := by
  rw [point_support]
  exact mem_singleton _

theorem pre_point {U : Opens A.X.space} (hx : x ∈ U) :
    (A.X.inclusion U).val.base ⁻¹' ({x} : Set A.X.space) = {⟨x,hx⟩} := by
  ext p
  exact ⟨fun h => Subtype.ext h, by rintro rfl; exact rfl⟩

theorem restrict_point {U : Opens A.X.space} (hx : x ∈ U) :
    extendIdeal (A.X.inclusion U) (A.atPoint x).I =
      vanishing (A.X.restrict U) {⟨x,hx⟩} := by
  rw [show (A.atPoint x).I = vanishing A.X {x} from rfl,
    IdentityGluing.vanishing_pull,pre_point hx]

/-- For a pointed holomorphic map the ideal condition is automatic,
even at the level of sheaves on the entire domain. -/
theorem respects_iff {U : Opens A.X.space} (hx : x ∈ U)
    (f : A.X.restrict U ⟶ B.X) :
    Respects (A.atPoint x).I (B.atPoint y).I (A.X.inclusion U) f ↔
      f.val.base ⟨x,hx⟩ = y := by
  constructor
  · intro h
    have t := h.support ⟨x,hx⟩ (mem_point x)
    exact (point_support y).le t
  · intro h
    rw [Respects,restrict_point hx,below_pulls]
    apply AnalyticGeometry.vanishing_pull
    rintro _ rfl
    exact h

theorem matches_iff_point {U : Opens A.X.space} {V : Opens B.X.space}
    (hx : x ∈ U) (hy : y ∈ V) (e : A.X.restrict U ≅ B.X.restrict V) :
    Matches (A.atPoint x) (B.atPoint y) e ↔ e.hom.val.base ⟨x,hx⟩ = ⟨y,hy⟩ := by
  rw [ANM.matches_iff,respects_iff hx,respects_iff hy]
  refine ⟨fun h => Subtype.ext h.1,fun h => ⟨congrArg Subtype.val h,?_⟩⟩
  have i := congrArg (fun f : A.X.restrict U ⟶ A.X.restrict U =>
    f.val.base ⟨x,hx⟩) e.hom_inv_id
  change e.inv.val.base (e.hom.val.base ⟨x,hx⟩) = ⟨x,hx⟩ at i
  rw [h] at i
  exact congrArg Subtype.val i

end RedCpxSp
end
end ANNS.ChapterIV