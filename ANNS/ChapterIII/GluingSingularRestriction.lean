module

public import ANNS.ChapterIII.OverlappingWindows
public import ANNS.ChapterIII.DescentNearCompact
public import ANNS.ChapterIII.RestrictTransport

/-! # ANNS III.2.100. The wedge is intrinsic on arbitrary common open sets, with no choice of common buffers or regularization -/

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

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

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
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Family p n}
    {T : Field (Current D) n}

theorem IsWedge.overlap (ho : Overlap h a q q' Ω D)
    (hs : IsWedge h a C K q T₀ U Ω u S) (ht : IsWedge h a C K q' T₀ V D v T)
    (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (hu : Potential Ω u) (hv : Potential D v)
    (he : PotentialCurrent.current Ω u =
      pullCurrent ho.transition (PotentialCurrent.current D v)) :
    S = pullCurrent ho.transition T := by
  apply Restriction.current_ext
  intro B hc hi
  let F := toChart h a q q'
  have hk : IsCompact (F '' B) :=
    hc.image_of_continuousOn (ho.transition.forward.continuousOn.mono hi)
  have hm : F '' B ⊆ D := ((ho.transition.map).mono_left hi).image_subset
  obtain ⟨D₂,ho₂,h₂,G,hd⟩ := descent_near_compact hv.psh hk hm
  obtain ⟨B',hc',hb',hs'⟩ := exists_compact_between hk D₂.isOpen ho₂
  let D₁ : Opens (H n) := ⟨interior B',isOpen_interior⟩
  let W : Window h a q' D₁ D₂ := ⟨B',hc',interior_subset,hs',
    fun _ hz ↦ (ho.into (h₂ (hs' hz))).1⟩
  have h₁ : D₁ ≤ D := (W.inner.trans W.outer).trans h₂
  obtain ⟨W'⟩ := ho.pull_window h₂ W
  refine ⟨ho.back D₁, ho.inside D₁,fun z hz ↦ ⟨hi hz,hb' ⟨z,hz,rfl⟩⟩,?_⟩
  rw [restrict_pull ho.transition (ho.smaller h₁).transition (ho.inside D₁) h₁]
  apply (hs.restrict (ho.inside D₁) W').glued (ho.smaller h₁) (ho.smaller h₂)
    (ht.restrict h₁ W) hd h₀ hp (hu.mono (ho.inside D₂)) (hv.mono h₂)
  rw [← PotentialCurrent.restrict_current (ho.inside D₂) hu,he,
    restrict_pull ho.transition (ho.smaller h₂).transition (ho.inside D₂) h₂,
    PotentialCurrent.restrict_current h₂ hv]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
