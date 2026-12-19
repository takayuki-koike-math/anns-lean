module

public import ANNS.ChapterIII.RegularAcrossOpen
public import ANNS.ChapterIII.RegularIntegrationChart

/-! # ANNS III.2.96. The change between two proper sources is holomorphic over the regular part -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

variable (u : Source R A) (c : u.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]

omit [Nonempty (regularPart R A)] in
theorem comparisonMap :
    ∃ g : s.domain.restrict s.good ⟶ u.domain.restrict u.good,
      g ≫ inclusion _ u.good ≫ u.map = inclusion _ s.good ≫ s.map := by
  obtain ⟨d,hd⟩ := s.regular_iso
  obtain ⟨e,he⟩ := u.regular_iso
  refine ⟨d.hom ≫ e.inv,?_⟩
  rw [← he,Category.assoc,Iso.inv_hom_id_assoc,hd]

def change : OpenPartialHomeomorph s.domain.space u.domain.space :=
  s.lift.symm.trans u.lift

theorem change_source (x : s.domain.space) :
    x ∈ (s.change u).source ↔ x ∈ s.good := by
  change _ ↔ x ∈ (s.good : Set s.domain.space)
  rw [← s.lift_target]
  exact ⟨fun hx ↦ hx.1,fun hx ↦ ⟨hx,u.lift_source _⟩⟩

theorem change_apply (x : s.good) :
    s.change u x.val = u.lift (s.regularHomeo x) := by
  have he : s.lift (s.regularHomeo x) = x.val :=
    congrArg Subtype.val (s.regularHomeo.symm_apply_apply x)
  exact congrArg u.lift ((congrArg s.lift.symm he.symm).trans (s.lift.left_inv (s.lift_source _)))

theorem change_regular {x : s.domain.space} (hx : x ∈ s.good) :
    s.smooth.chart.atlas.RegularAt u.smooth.chart.atlas (s.change u) x := by
  obtain ⟨g,hg⟩ := s.comparisonMap u
  apply local_regular s.smooth.chart u.smooth.chart (g ≫ inclusion _ _) _ hx
    ((s.change u).continuousAt ((s.change_source u x).mpr hx))
  intro z
  have hp : u.map.val.base (g.val.base z).val = s.map.val.base z.val :=
    congrArg (fun f : s.domain.restrict s.good ⟶ subspace R A ↦ f.val.base z) hg
  have he : u.regularHomeo (g.val.base z) = s.regularHomeo z :=
    Subtype.ext (congrArg (vanishing R A).j hp)
  rw [s.change_apply u z,← he]
  exact congrArg Subtype.val (u.regularHomeo.symm_apply_apply _)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
