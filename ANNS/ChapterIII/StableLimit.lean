module

public import ANNS.ChapterIII.StableLocal

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages.Stabilizes

open LimitGluing
attribute [local instance] enter_open
variable {b : Stages R W} (s : b.Stabilizes)

abbrev space := total s.tiles
abbrev mapTo : s.space ⟶ R := projection s.tiles

theorem space_complex : IsComplexSpace s.space :=
  LimitGluing.complex _ b.start.target s.covers

theorem admits : b.Admits s.mapTo :=
  admissible_projection s.tiles s.covers

def tail (n : ℕ) : s.space ⟶ b.level n := (s.admits.2.2 n).choose

theorem factor (n : ℕ) : s.tail n ≫ b.initial n = s.mapTo :=
  (s.admits.2.2 n).choose_spec

theorem compatible (n : ℕ) : s.tail n = s.tail (n+1) ≫ b.edge n := by
  apply s.admits.unique s.space_complex (s.factor n)
  rw [Category.assoc,← b.next,s.factor]

theorem tail_proper (n : ℕ) : IsProperMap (s.tail n).val.base := by
  let := (b.initial_over n).source.hausdorff
  let := remark_2_30 (b.initial_over n).source
  refine (isProperMap_iff_isCompact_preimage (X := s.space.space)
    (Y := (b.level n).space)).mpr ⟨(s.tail n).val.base.hom.continuous,fun K hK => ?_⟩
  have hk := hK.image (b.initial n).val.base.hom.continuous
  apply (s.proper.isCompact_preimage hk).of_isClosed_subset
    (hK.isClosed.preimage (s.tail n).val.base.hom.continuous)
  intro p hp
  refine ⟨(s.tail n).val.base p,hp,?_⟩
  exact congrArg (fun u : s.space ⟶ R => u.val.base p) (s.factor n)

theorem tail_onto (n : ℕ) : Function.Surjective (s.tail n).val.base := by
  have a := b.initial_over n
  have he : (b.initial n).val.base ⁻¹' Wᶜ ⊆ range (s.tail n).val.base := by
    intro z hz
    obtain ⟨p,hp⟩ := s.onto ((b.initial n).val.base z)
    refine ⟨p,(a.away.injective hz ?_).symm⟩
    change _ = (s.tail n ≫ b.initial n).val.base p
    rw [s.factor]
    exact hp.symm
  exact fun y => closure_minimal he (s.tail_proper n).isClosedMap.isClosed_range (a.dense y)

end Stages.Stabilizes


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
