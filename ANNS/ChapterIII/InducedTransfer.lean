module

public import ANNS.ChapterIII.SeriesRestriction

/-! # ANNS III.2.100. Independence of local integrability from the potential in a fixed ambient chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

namespace Direct

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Series p n}
    {T : Field (Current D) n}


variable (C K)

include C K in
theorem IntegrableAlong.change (hv : IntegrableAlong h a A p q U v)
    (he : Shift U u v) : IntegrableAlong h a A p q U u := by
  obtain ⟨ha,hd,P,hP⟩ := hv
  obtain ⟨r,hr,he⟩ := he
  let s := RegularIntegration.regularParam (example_2_31_i h) ha
  let b := RegularIntegration.regular_pure (example_2_31_i h) ha hd
  refine ⟨ha,hd,P,fun {Ω V} hi W => ?_⟩
  let Q := s.series h a b C K q W P ha hd
  have hf : Q.Inside V := s.series_inside h a b C K q W P ha hd
  have hc : ContDiffOn ℝ ∞ r U := Complex.reCLM.contDiff.comp_contDiffOn (hr.smooth U.isOpen)
  have hv : Q.Admissible v := ⟨(hP hi W).1,(hP hi W).2⟩
  have hq := Q.transferred hf hv (Q.smooth_mass hf (hc.continuousOn.mono hi)) (he.mono hi)
  exact ⟨hq.piece,hq.summable⟩

open Atlas.Potential
variable {P P' : Data h.chart.atlas} {w w' : R.space} {L O : Opens R.space}
    {y : R.space} {B : Global h.chart.atlas}


/-- At the center x use its chosen ambient chart. Any potential defined near x works. -/
def AlongAt (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (A : Set R.space) (p : ℕ) (P : Data h.chart.atlas) (x : R.space) : Prop :=
  ∃ w : R.space,∃ L : Opens R.space,x ∈ L ∧ L ≤ P.domain w ∧
    IntegrableAlong h a A p x (patchRegion h a x L) (P.function w ∘ (a.coord x).symm)

include C K in
theorem AlongAt.representative (hx : AlongAt h a A p P x)
    (he : P.toGlobal = P'.toGlobal) (hw : x ∈ P'.domain w') :
    ∃ L : Opens R.space,x ∈ L ∧ L ≤ P'.domain w' ∧
      IntegrableAlong h a A p x (patchRegion h a x L)
        (P'.function w' ∘ (a.coord x).symm) := by
  obtain ⟨w,L,hl,hi,hm⟩ := hx
  let O := L ⊓ P'.domain w'
  have hi' : O ≤ L := inf_le_left
  have hj : O ≤ P'.domain w' := inf_le_right
  have hu := (P.valid w).mono (hi'.trans hi)
  have hv := (P'.valid w').mono hj
  have heq := Atlas.Potential.equal_chart hv hu (a.admitted x)
    (fun z hz => (global_eq.mp he.symm).on_overlap w' w z (hj hz) (hi (hi' hz)))
  exact ⟨O,⟨hl,hw⟩,hj,IntegrableAlong.change C K (hm.mono (region_le ⟨n,a.coord x⟩ hi'))
    ((PotentialCurrent.current_eq (hv.local (a.admitted x)) (hu.local (a.admitted x))).mp heq)⟩

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
