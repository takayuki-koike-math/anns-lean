module

public import ANNS.ChapterIII.WeightToChart

/-! # ANNS III.2.103. Nonnegativity of one term of the partition of a strong manifold test -/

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

open Plurisubharmonic.Representation Integration.Lelong
open Bidegree (StrongAt)
open Bidegree.Frame


variable {h a C K} {q : R.space} {f g : FormTest h a C K}
    {u v : H n → FormValue n} {T₀ : Current h a C K} {Ω : Opens (H n)}

theorem RowPositive.piece (hr : RowPositive h a C K T₀ q (region ⟨n,a.coord q⟩ U))
    (hn : 0 < n) (hf : Strong h a C (n-1) f.val)
    {w : R.space → ℝ} (hw : letI := a.charted
      ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport w) (hs : tsupport w ⊆ (a.coord q).source ∩ U)
    (hp : ∀ x,0 ≤ w x) :
    ∃ g : FormTest h a C K,0 ≤ T₀ g ∧
      ∀ x,pointLM h a C K _ x g = w x • pointLM h a C K _ x f := by
  obtain ⟨φ,hφ,hc⟩ := weight_in_chart h a q hw hk hs hp
  let F := Source.localForm h a C f.val q
  let η (z) := φ z • F z
  have hd : ContDiffOn ℝ ∞ F (a.coord q).target := local_smooth h a C f.val q
  have ht : tsupport η ⊆ tsupport (⇑φ) := by
    apply closure_mono
    intro z hz hz'
    apply hz
    unfold η
    rw [show φ z = 0 from hz']
    exact zero_smul ℝ (F z)
  have hm : tsupport η ⊆ (a.coord q).target := fun _ hz ↦ (φ.tsupport_subset (ht hz)).1
  obtain ⟨g,hg⟩ := exists_lift h a C K q (φ.contDiff.contDiffOn.smul hd) hm
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ht)
  refine ⟨g,hr.fields hn (fun _ hz ↦ hz.1) φ hφ F (hd.mono fun _ hz ↦ hz.1)
    (fun z hz ↦ strong_in_chart h a C K hf q z hz.1) hg,?_⟩
  intro x
  by_cases hx : x ∈ (a.coord q).source
  · have he : Source.localForm h a C g.val q (a.coord q x) =
        w x • Source.localForm h a C f.val q (a.coord q x) := by
      rw [← hc x hx]
      exact hg.localForm _ ((a.coord q).map_source hx)
    apply ContinuousAlternatingMap.ext
    intro t
    change atPoint h a C g.val x t = w x • atPoint h a C f.val x t
    rw [change_point h a C g.val hx,change_point h a C f.val hx,he]
    rfl
  have hz : w x = 0 := image_eq_zero_of_notMem_tsupport (fun e ↦ hx (hs e).1)
  rw [hg.off _ hx,hz]
  exact (zero_smul ℝ (pointLM h a C K _ x f)).symm

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
