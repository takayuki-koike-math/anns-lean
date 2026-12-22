module

public import ANNS.ChapterIII.LocalTestEvaluation

/-! # ANNS III.2.103. Compactly supported forms in one chart, extended by zero -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold


abbrev FormValue (n : ℕ) := Bidegree.Frame.Alt n ((n-1)*2)

structure Writes (q : R.space) (f : FormTest h a C K) (u : H n → FormValue n) : Prop where
  off : ∀ x,x ∉ (a.coord q).source → pointLM h a C K _ x f = 0
  localForm : ∀ z ∈ (a.coord q).target,chartLM h a C K _ q z f = u z


variable {h a C K} {q : R.space} {f g : FormTest h a C K}
    {u v : H n → FormValue n} {T₀ : Current h a C K} {Ω : Opens (H n)}

theorem Writes.unique (hf : Writes h a C K q f u) (hg : Writes h a C K q g u) : f = g := by
  apply point_ext h a C K
  intro x
  by_cases hx : x ∈ (a.coord q).source
  · have he := (hf.localForm _ ((a.coord q).map_source hx)).trans
      (hg.localForm _ ((a.coord q).map_source hx)).symm
    apply ContinuousAlternatingMap.ext
    intro w
    exact (change_point h a C f.val hx w).trans
      ((DFunLike.congr_fun he _).trans (change_point h a C g.val hx w).symm)
  rw [hf.off _ hx,hg.off _ hx]

theorem Writes.zero (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (q : R.space) :
    Writes h a C K q 0 0 :=
  ⟨fun _ _ ↦ map_zero _,fun _ _ ↦ map_zero _⟩

theorem Writes.add (hf : Writes h a C K q f u) (hg : Writes h a C K q g v) :
    Writes h a C K q (f+g) (u+v) := by
  constructor
  · intro x hx
    rw [map_add,hf.off x hx,hg.off x hx,zero_add]
  intro z hz
  rw [map_add,hf.localForm z hz,hg.localForm z hz,Pi.add_apply]

theorem Writes.smul (hf : Writes h a C K q f u) (c : ℝ) :
    Writes h a C K q ((c:ℂ) • f) (c • u) := by
  constructor
  · intro x hx
    rw [map_smul,hf.off x hx]
    apply ContinuousAlternatingMap.ext
    intro v
    exact mul_zero (c:ℂ)
  intro z hz
  rw [map_smul,hf.localForm z hz,Pi.smul_apply]
  exact Complex.coe_smul c (u z)

open ChartScalarReconstruction Bundle ManifoldPullback OrientedAtlasIntegral ManifoldSimplexCurrents

theorem exists_lift (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (q : R.space)
    (hu : ContDiffOn ℝ ∞ u (a.coord q).target)
    (ht : tsupport u ⊆ (a.coord q).target) (hk : HasCompactSupport u) :
    ∃ f,Writes h a C K q f u := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let c := a.coord q
  have hc := a.orientedCover.smooth q
  obtain ⟨f,hf⟩ := ChartTest.exists_test c hc u C K hu ht hk
  refine ⟨f,⟨fun x hx ↦ ?_,?_⟩⟩
  · exact atPoint_zero h a C ((congrFun hf x).trans (ChartTest.extend_off c u hx))
  intro z hz
  change coordinate c (ManifoldSimplexCurrents.scalarForm C f.val) z = _
  rw [hf]
  exact ChartTest.extend_coord c hc u hz

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
