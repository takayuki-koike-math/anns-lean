module

public import ANNS.ChapterIII.PairedNull

/-! # ANNS III.2.96. Real coordinate charts on the actual regular part and conull image in each chart of the source -/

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

variable [Nonempty (regularPart R A)]

def lift : OpenPartialHomeomorph (regularPart R A) s.domain.space :=
  s.regularHomeo.symm.toOpenPartialHomeomorph.trans
    (s.good.openPartialHomeomorphSubtypeCoe (Nonempty.map s.regularHomeo.symm inferInstance))

theorem lift_source (x : regularPart R A) : x ∈ s.lift.source := by
  simp [lift]

theorem lift_target : s.lift.target = (s.good : Set s.domain.space) := by
  simp [lift]

theorem lift_apply (x : regularPart R A) : s.lift x = (s.regularHomeo.symm x).val := rfl

theorem project_lift (x : regularPart R A) : s.project (s.lift x) = x.val :=
  congrArg Subtype.val (s.regularHomeo.apply_symm_apply x)

def param (y : s.domain.space) : OpenPartialHomeomorph (regularPart R A) (Model p) :=
  s.lift.trans (coord b y)

theorem param_source (y : s.domain.space) (x : regularPart R A) :
    x ∈ (s.param b y).source ↔ s.lift x ∈ (coord b y).source :=
  ⟨fun hx ↦ hx.2,fun hx ↦ ⟨s.lift_source x,hx⟩⟩

theorem param_target (y : s.domain.space) {z : Model p} :
    z ∈ (s.param b y).target ↔ z ∈ (coord b y).target ∧ (coord b y).symm z ∈ s.good := by
  rw [param,OpenPartialHomeomorph.trans_target,s.lift_target]
  rfl

theorem param_symm (y : s.domain.space) {z : Model p} (hz : z ∈ (s.param b y).target) :
    s.lift ((s.param b y).symm z) = (coord b y).symm z := s.lift.right_inv hz.2

theorem param_image (y : s.domain.space) {z : Model p} (hz : z ∈ (s.param b y).target) :
    ((s.param b y).symm z).val = s.project ((coord b y).symm z) := by
  rw [← s.project_lift ((s.param b y).symm z),s.param_symm b y hz]

theorem param_conull (y : s.domain.space) :
    (s.param b y).target =ᵐ[volume] (coord b y).target := by
  filter_upwards [s.paired_ae b y] with z hz
  exact (s.param_target b y).trans ⟨And.left,fun hy ↦ ⟨hy,hz hy⟩⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
