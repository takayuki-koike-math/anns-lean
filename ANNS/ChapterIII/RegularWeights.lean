module

public import ANNS.ChapterIII.RegularIntegrationFormula
public import ANNS.ChapterIII.IntegrationCarrier

/-! # ANNS III.2.96. Partitions restricted to the regular locus. Each mixed summand remains integrable up to the missing set -/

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

variable (C : Centers h a) (K : CompactExhaustion R.space)
    (g : Form h a C (p * 2)) (L : Compacts s.domain.space) (P : s.Weights b L)

theorem lift_continuous : Continuous s.lift :=
  continuous_subtypeVal.comp s.regularHomeo.symm.continuous

theorem mixed (w : u.domain.space → ℝ) (hw : Continuous w) (hc : HasCompactSupport w) :
    letI := charted b
    ∀ i : P.Index, IntegrableOn (fun z ↦
      (P.weight i (s.lift ((s.param b (P.chart i)).symm z)) *
        w (u.lift ((s.param b (P.chart i)).symm z))) • s.density h a b C g (P.chart i) z)
        (s.param b (P.chart i)).target volume := by
  let := charted b
  intro i
  let d := s.param b (P.chart i)
  obtain ⟨M,hM⟩ := hw.bounded_above_of_compact_support hc
  have ht := (hw.comp u.lift_continuous).comp_continuousOn d.continuousOn_symm
  have hi := (s.absolute h a b C g L P i).bdd_smul M
    (ht.aestronglyMeasurable d.open_target.measurableSet)
    (Eventually.of_forall (fun z ↦ hM _))
  refine hi.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.smul_apply,Function.comp_apply]
  rw [mul_smul]
  exact smul_comm (w (u.lift (d.symm z))) (P.weight i (s.lift (d.symm z)))
    (s.density h a b C g (P.chart i) z)

theorem reg_subordinate :
    letI := charted b
    ∀ i : P.Index, Function.support (P.weight i ∘ s.lift) ⊆ (s.param b (P.chart i)).source := by
  let := charted b
  intro i x hx
  exact (s.param_source b _ x).mpr (P.subordinate i (subset_tsupport (P.weight i) hx))

variable (f : Test h a C K (p * 2))

def bound : Set (regularPart R A) := Subtype.val ⁻¹' (carrier h a C K f : Set R.space)

theorem reg_one (Q : s.Weights b (s.pulledCarrier h a C K f)) :
    letI := charted b
    ∀ x ∈ bound (A := A) h a C K f, ∑ i, Q.weight i (s.lift x) = 1 := by
  let := charted b
  intro x hx
  apply Q.sum_eq_one
  change s.project (s.lift x) ∈ carrier h a C K f
  rwa [s.project_lift]

theorem reg_support (y : s.domain.space) (z : Model p) (hz : z ∈ (s.param b y).target)
    (ho : (s.param b y).symm z ∉ bound (A := A) h a C K f) :
    s.density h a b C f.val y z = 0 := by
  apply s.density_supported h a b C K f y z hz.1
  change s.project ((coord b y).symm z) ∉ carrier h a C K f
  rwa [← s.param_image b y hz]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
