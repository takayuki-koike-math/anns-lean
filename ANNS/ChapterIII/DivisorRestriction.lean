module

public import ANNS.ChapterIII.DivisorBranch

/-! # ANNS III.2.59. Restriction preserves local finiteness, addition, effectivity and support -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

open Components

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem admissible_restriction (h : IsComplexSpace R) (L : Divisor T) :
    Admissible (coefficient i L) := by
  let := remark_2_30 h
  intro x
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  let F (P : Component T) := {Q : {Q : Component R // Over i Q P} |
    (Q.val.val ∩ K).Nonempty}
  have hF (P : Component T) : (F P).Finite := (over_finite i h P).finite_nonempty_inter_compact hK
  have hf := on_compact L (hK.image i.val.base.hom.continuous)
  have hb := hf.biUnion fun P _ ↦ (hF P).image Subtype.val
  refine ⟨K,hx,hb.subset ?_⟩
  rintro Q ⟨hn,y,hy,hy'⟩
  unfold coefficient at hn
  split at hn
  next he =>
    exact mem_iUnion₂.mpr ⟨he.choose,⟨hn,_,he.choose_spec.1.2.2 hy,y,hy',rfl⟩,
      ⟨Q,he.choose_spec⟩,⟨y,hy,hy'⟩,rfl⟩
  next => exact False.elim (hn rfl)

def restrict (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val] (h : IsComplexSpace R) :
    Divisor T →+ Divisor R where
  toFun L := ⟨coefficient i L,admissible_restriction i h L⟩
  map_zero' := by
    apply ext
    intro Q
    change coefficient i 0 Q = 0
    unfold coefficient
    split <;> rfl
  map_add' L M := by
    apply ext
    intro Q
    change coefficient i (L + M) Q = coefficient i L Q + coefficient i M Q
    unfold coefficient
    split
    · rfl
    · exact (add_zero _).symm

variable (h : IsComplexSpace R)

theorem restrict_eq (k : IsComplexSpace T) (L : Divisor T)
    {P : Component T} {Q : Component R} (ho : Over i Q P) :
    (restrict i h L).val Q = L.val P :=
  coefficient_eq i h k L ho

theorem effective_restrict {L : Divisor T} (he : Effective L) :
    Effective (restrict i h L) := by
  intro Q
  change 0 ≤ coefficient i L Q
  unfold coefficient
  split
  · exact he _
  exact le_rfl

theorem support_restrict (k : IsComplexSpace T) (hd : ConstantDim T) (L : Divisor T) :
    support (restrict i h L) = i.val.base ⁻¹' support L := by
  ext x
  constructor
  · rintro ⟨Q,hq,hx⟩
    change coefficient i L Q ≠ 0 at hq
    unfold coefficient at hq
    split at hq
    next he => exact ⟨he.choose,hq,he.choose_spec.1.2.2 hx⟩
    next => exact False.elim (hq rfl)
  rintro ⟨P,hp,hx⟩
  obtain ⟨Q,hQ,he⟩ := mem_iUnion₂.mp ((over_cover i h hd P).ge hx)
  exact ⟨Q,(restrict_eq i h k L hQ).symm ▸ hp,he⟩

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
