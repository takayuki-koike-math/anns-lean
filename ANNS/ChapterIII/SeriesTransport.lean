module

public import ANNS.ChapterIII.SeriesRealization
public import ANNS.ChapterIII.SeriesTrim

/-! # ANNS III.2.100. Restriction, change of chart and comparison on arbitrary overlaps. -/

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

theorem Realizes.trim (hQ : Realizes h a C K q T₀ U Ω Q)
    (hi : D ≤ Ω) (W : Window h a q D V) :
    Realizes h a C K q T₀ V D (Q.trim W.compact.isClosed) := by
  refine ⟨W.inner.trans W.outer,W.inner.trans W.chart,
    Q.trim_inside W.compact W.outer,fun η f he ↦ ?_⟩
  exact (Q.trim_integral hi W.compact.isClosed W.inner Q.one η).symm.trans
    (hQ.value _ _ (he.push hi))

theorem IsWeighted.restrict (hs : IsWeighted h a C K q T₀ U Ω u S)
    (hi : D ≤ Ω) (W : Window h a q D V) :
    IsWeighted h a C K q T₀ V D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨Q,hQ,h₀,rfl⟩ := hs
  exact ⟨_,hQ.trim hi W,Q.trim_admissible W.compact.isClosed h₀,
    Q.trim_weighted hi W.compact.isClosed W.inner _⟩

theorem IsWedge.restrict (hs : IsWedge h a C K q T₀ U Ω u S)
    (hi : D ≤ Ω) (W : Window h a q D V) :
    IsWedge h a C K q T₀ V D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨T,hT,rfl⟩ := hs
  exact ⟨_,hT.restrict hi W,restrict_dd hi T⟩

theorem Realizes.mono (hQ : Realizes h a C K q T₀ U Ω Q) (hi : D ≤ Ω) :
    Realizes h a C K q T₀ U D Q := by
  refine ⟨hi.trans hQ.sub,Set.Subset.trans hi hQ.chart,hQ.inside,fun η f he ↦ ?_⟩
  rw [← hQ.value _ _ (he.push hi),Series.functional_apply,Series.functional_apply]
  apply tsum_congr
  intro i
  let P := Q.sheet i
  change (∫ z in P.box,P.atPoint (fun _ ↦ 1) η z) =
    ∫ z in P.box,P.atPoint (fun _ ↦ 1) (Restriction.push hi η) z
  simp only [Piece.atPoint,ev_push]

theorem IsWeighted.mono (hs : IsWeighted h a C K q T₀ U Ω u S) (hi : D ≤ Ω) :
    IsWeighted h a C K q T₀ U D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨Q,hQ,ha,rfl⟩ := hs
  refine ⟨Q,hQ.mono hi,ha,?_⟩
  apply action_ext
  intro φ w
  rw [restrict_action,Series.weighted_action,Series.weighted_action,
    Series.functional_apply,Series.functional_apply]
  apply tsum_congr
  intro i
  let P := Q.sheet i
  let η := φ ⊗ₜ[ℂ] w
  change (∫ z in P.box,P.atPoint (realValue u) (Restriction.push hi η) z) =
    ∫ z in P.box,P.atPoint (realValue u) η z
  simp only [Piece.atPoint,ev_push]

theorem IsWedge.mono (hs : IsWedge h a C K q T₀ U Ω u S) (hi : D ≤ Ω) :
    IsWedge h a C K q T₀ U D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨W,hW,rfl⟩ := hs
  exact ⟨_,hW.mono hi,restrict_dd hi W⟩

theorem Realizes.transport (hQ : Realizes h a C K q T₀ U Ω Q)
    (hQ' : Realizes h a C K q' T₀ V D Q') (H : Overlap h a q q' Ω D)
    (η : Field (Bidegree.Test D) n) :
    Q.functional Ω Q.one (pullTest H.transition η) = Q'.functional D Q'.one η := by
  obtain ⟨f,hf⟩ := extension (r := p*2) h a C K q hQ.chart (pullTest H.transition η)
  have hg := hf.transport H
  rw [show pullTest H.transition.symm (pullTest H.transition η) = η from pullTest_cancel H.transition.symm η] at hg
  exact (hQ.value _ _ hf).trans (hQ'.value _ _ hg).symm

theorem IsWeighted.change_chart (H : Overlap h a q q' Ω D) (H' : Overlap h a q q' U V)
    (hs : IsWeighted h a C K q T₀ U Ω (v ∘ toChart h a q q') S)
    (ht : IsWeighted h a C K q' T₀ V D v T) (hd : Descent V v G) :
    S = pullCurrent H.transition T := by
  obtain ⟨P,hP,h₀,rfl⟩ := hs
  obtain ⟨Q,hQ,h₁,rfl⟩ := ht
  have d := hd.comp H'.transition
  apply action_ext
  intro φ w
  let η := φ ⊗ₜ[ℂ] w
  rw [pullCurrent_action,Series.weighted_action,Series.weighted_action]
  apply tendsto_nhds_unique (P.weighted_limit d hP.inside h₀ η)
  refine (Q.weighted_limit hd hQ.inside h₁ (pullTest H.transition.symm η)).congr'
    (Eventually.of_forall fun j ↦ ?_)
  dsimp only
  rw [Q.multiply_weight _ ((hd.differentiable j).mono hQ.sub),
    P.multiply_weight _ ((d.differentiable j).mono hP.sub),
    ← hP.transport hQ H,multiply_pull H.transition _ ((d.differentiable j).mono hP.sub),
    pullTest_cancel H.transition]

theorem IsWedge.change_chart (H : Overlap h a q q' Ω D) (H' : Overlap h a q q' U V)
    (hs : IsWedge h a C K q T₀ U Ω (v ∘ toChart h a q q') S)
    (ht : IsWedge h a C K q' T₀ V D v T) (hd : Descent V v G) :
    S = pullCurrent H.transition T := by
  obtain ⟨_,hS,rfl⟩ := hs
  obtain ⟨_,hT,rfl⟩ := ht
  rw [hS.change_chart H H' hT hd,dd_pull]

theorem IsWedge.glued (H : Overlap h a q q' Ω D) (H' : Overlap h a q q' U V)
    (hs : IsWedge h a C K q T₀ U Ω u S)
    (ht : IsWedge h a C K q' T₀ V D v T) (hd : Descent V v G)
    (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p) (hu : Potential U u) (hv : Potential V v)
    (he : PotentialCurrent.current U u =
      pullCurrent H'.transition (PotentialCurrent.current V v)) :
    S = pullCurrent H.transition T := by
  rw [PotentialCurrent.change_chart H'.transition hv] at he
  exact (hs.independent h₀ hp (hv.transport H'.transition) hu he.symm).change_chart H H' ht hd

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

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
