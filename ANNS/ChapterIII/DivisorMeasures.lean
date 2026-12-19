module

public import ANNS.ChapterIII.DivisorCurrentClosed

/-! # ANNS III.2.98. No coefficient measure is lost at the locally finite summation step -/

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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

namespace Family

variable {h a C K} (F : Family h a C K k) (D : Divisor R)

open MeasureTheory Coefficients

theorem carrier_mul {φ : R.space → ℂ} (hf : SmoothScalar h a φ) (f : Test h a C K k) :
    supp h a C (mulTest h a C K hf f).val ⊆ (carrier h a C K f : Set R.space) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let V := C.formCover (Fin k)
  exact (V.mem_supported_iff (carrier h a C K f).isCompact.isClosed _).mp
    (V.smoothMultiply_supported φ hf f.val (V.sectionCarrier_supported f))

theorem measures_mono {X : Type} [TopologicalSpace X] [MeasurableSpace X] {U V : Set X}
    (he : U ⊆ V) : measures U ≤ measures V := by
  apply Submodule.span_mono
  rintro S ⟨ν,hn,hν,hr⟩
  exact ⟨ν,hn,fun B hb hd ↦ hν B hb (hd.mono_right he),hr⟩

theorem total_measures {U : Component R → Set R.space}
    (ht : ∀ P,MeasureCoefficients h a C K (U P) k (F.term P)) :
    MeasureCoefficients h a C K (⋃ P,⋃ (_ : D.val P ≠ 0),U P) k (F.total D) := by
  let := borel R.space
  intro f
  choose S hs he using fun P ↦ ht P f
  let L := carrier h a C K f
  let M := (on_compact D L.isCompact).toFinset
  refine ⟨∑ P ∈ M,(D.val P : ℂ) • S P,?_,?_⟩
  · apply Submodule.sum_mem
    intro P hp
    have hn := ((on_compact D L.isCompact).mem_toFinset.mp hp).1
    exact Submodule.smul_mem _ _ (measures_mono
      (show U P ⊆ ⋃ Q,⋃ (_ : D.val Q ≠ 0),U Q from fun _ hq ↦
        mem_iUnion₂.mpr ⟨P,hn,hq⟩) (hs P))
  · intro φ hφ
    rw [F.finite_sum D _ L.isCompact (carrier_mul hφ f),Finset.sum_apply]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [he P φ hφ]; rfl

end Family

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
