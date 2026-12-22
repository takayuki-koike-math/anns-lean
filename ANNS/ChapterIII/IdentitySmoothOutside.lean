module

public import ANNS.ChapterIII.IdentityPointStep

/-! # ANNS III.2.71–72. Regularity on the complement at each step -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}

/-- Only the complement needs to be nonsingular during the induction. -/
def SmoothOff (R : LocRingSpC) (W : Set R.space) : Prop :=
  ∀ x : R.space, x ∉ W → NonSingularAt R x

theorem smooth_off (h : IsComplexManifold R) (W : Set R.space) : SmoothOff R W :=
  fun x _ => h.chart x

theorem smooth_preimage (a : Over π W) (h : SmoothOff R W) :
    SmoothOff G (π.val.base ⁻¹' W) := by
  obtain ⟨L,b,hb,hf,hg⟩ := a.away
  intro y hy
  obtain ⟨x,rfl⟩ := hf.ge hy
  obtain ⟨n,hn⟩ := h _ hy
  exact ⟨n,(ModeledAt.open_iff b).mpr ((ModeledAt.open_iff (b ≫ π)).mp hn)⟩

theorem manifold_of_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hs : W ⊆ range i.val.base)
    (hr : SmoothOff R W) (k : IsComplexManifold T) : IsComplexManifold R := by
  apply (manifold_iff_nonSingular h).mpr
  intro x
  by_cases hx : x ∈ W
  · obtain ⟨y,rfl⟩ := hs hx
    obtain ⟨n,hn⟩ := k.chart y
    exact ⟨n,hn.open_image i⟩
  exact hr x hx

namespace Square

variable (D : Square i ρ π)

theorem above_support (h : W ⊆ range i.val.base) :
    π.val.base ⁻¹' W ⊆ range D.lift.val.base := by
  rw [D.full]
  exact preimage_mono h

theorem compare_set (W : Set R.space) :
    ρ.val.base ⁻¹' (i.val.base ⁻¹' W) = D.lift.val.base ⁻¹' (π.val.base ⁻¹' W) := by
  ext x
  rw [mem_preimage,mem_preimage,mem_preimage,mem_preimage,D.point]

include D in
theorem manifold (a : Over π W) (hs : W ⊆ range i.val.base)
    (h : SmoothOff R W) (k : IsComplexManifold S) : IsComplexManifold G :=
  manifold_of_open D.lift a.source (D.above_support hs) (smooth_preimage a h) k

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
