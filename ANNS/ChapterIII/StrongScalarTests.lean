module

public import ANNS.ChapterIII.RationalLelongLevels
public import ANNS.ChapterIII.TestPointwiseLinear
public import ANNS.ChapterIII.TestPointwiseChange

/-! # ANNS III.2.103. Positive tests add and dominate by pointwise evaluation on all complex planes -/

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

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

def Controls (p : ℕ) (f g : Test h a C K (p*2)) (x : R.space) : Prop :=
  ∀ L : H p →L[ℂ] H n,‖atPoint h a C f.val x (fun i ↦ L (Frame.paired p i))‖ ≤
    (atPoint h a C g.val x (fun i ↦ L (Frame.paired p i))).re

theorem zero_strong (p : ℕ) :
    Strong h a C p (0 : Test h a C K (p*2)).val := by
  intro x
  refine ⟨0,Frame.strong_zero _ _,?_⟩
  rw [map_zero]
  exact (pointLM h a C K _ x).map_zero

theorem add_strong {f g : Test h a C K (p*2)} (hf : Strong h a C p f.val)
    (hg : Strong h a C p g.val) : Strong h a C p (f+g).val := by
  intro x
  obtain ⟨u,hu,he⟩ := hf x
  obtain ⟨v,hv,hd⟩ := hg x
  refine ⟨u+v,Frame.strong_add hu hv,?_⟩
  rw [map_add,← he,← hd]
  exact (pointLM h a C K _ x).map_add f g

theorem eval_nonneg {g : Test h a C K (p*2)} (hg : Strong h a C p g.val)
    (x : R.space) (L : H p →L[ℂ] H n) :
    0 ≤ (atPoint h a C g.val x (fun i ↦ L (Frame.paired p i))).re := by
  obtain ⟨w,hw,he⟩ := hg x
  rw [he]
  obtain ⟨z,hz,he'⟩ := (Positivity.nonneg_iff_coeff _).mp (Frame.strong_nonneg L hw)
  rw [he',Complex.ofReal_re]
  exact hz

theorem control_union {f g l : Test h a C K (p*2)} {D E : Set R.space}
    (hg : Strong h a C p g.val) (hl : Strong h a C p l.val)
    (hd : ∀ x ∈ D, Controls h a C K p f g x) (he : ∀ x ∈ E, Controls h a C K p f l x) :
    ∀ x ∈ D ∪ E, Controls h a C K p f (g+l) x := by
  intro x hx L
  rw [show atPoint h a C (g+l).val x = atPoint h a C g.val x + atPoint h a C l.val x from
    (pointLM h a C K _ x).map_add g l,ContinuousAlternatingMap.add_apply,Complex.add_re]
  rcases hx with hx|hx
  · exact (hd x hx L).trans (le_add_of_nonneg_right (eval_nonneg h a C K hl x L))
  exact (he x hx L).trans (le_add_of_nonneg_left (eval_nonneg h a C K hg x L))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
