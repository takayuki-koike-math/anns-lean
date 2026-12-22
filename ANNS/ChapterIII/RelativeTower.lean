module

public import ANNS.ChapterIII.RelativeSequence

/-! # ANNS III.2.71–72. Local finiteness survives identity extension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2760000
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
variable {M N : LocRingSpC} {φ : L ⟶ T} {ψ : C ⟶ T}
namespace Ambient

variable (H : Ambient i W) (t : Tower ρ (i.val.base ⁻¹' W))
    [LocallyRingedSpace.IsOpenImmersion i.val]

theorem finite (K : Set R.space) (hk : IsCompact K) : ∀ᶠ n in atTop,
    ∃ B ⊆ (H.level t n).proj.val.base ⁻¹' (W \ K),
      Over (H.tail t n) B ∧ Over (H.edge t n) B := by
  have hc := (H.level t 0).compact_locus K hk
  filter_upwards [t.finite _ hc] with n hn
  obtain ⟨A,ha,ht,he⟩ := hn
  have hb := ha.trans (Set.preimage_mono Set.sdiff_subset)
  exact ⟨_,(H.level t n).away_compact ha,
    (H.limitSpace t).over_map (H.level t n) (t.factor n).symm ht hb _
      (H.factor t n) (H.tail_patch t n),
    (H.level t (n+1)).over_map (H.level t n) (t.next n).symm he hb _
      (H.next t n) (H.edge_patch t n)⟩

/-- At level n this tower restricts to level n of the original tower. -/
def tower : Tower (H.limitSpace t).proj W where
  level n := (H.level t n).total
  initial n := (H.level t n).proj
  edge := H.edge t
  tail := H.tail t
  start := H.first t
  next n := (H.next t n).symm
  stage := H.stage t
  compatible := H.compatible t
  factor n := (H.factor t n).symm
  finite := H.finite t

def initial_square (n : ℕ) : Square i (t.initial n) ((H.tower t).initial n) :=
  (H.level t n).patch

def final_square : Square i ρ (H.limitSpace t).proj := (H.limitSpace t).patch

def edge_square (n : ℕ) : Square (H.initial_square t n).lift (t.edge n) ((H.tower t).edge n) where
  lift := (H.initial_square t (n+1)).lift
  immersion := (H.initial_square t (n+1)).immersion
  comm := H.edge_patch t n
  full := by
    rw [(H.initial_square t (n+1)).full,(H.initial_square t n).full,(H.tower t).next]
    rfl

def tail_square (n : ℕ) : Square (H.initial_square t n).lift (t.tail n) ((H.tower t).tail n) where
  lift := (H.final_square t).lift
  immersion := (H.final_square t).immersion
  comm := H.tail_patch t n
  full := by
    rw [(H.final_square t).full,(H.initial_square t n).full]
    exact congrArg (fun g : (H.limitSpace t).total ⟶ R =>
      g.val.base ⁻¹' range i.val.base) (H.factor t n).symm

end Ambient

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
