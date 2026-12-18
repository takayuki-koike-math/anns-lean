module

public import ANNS.ChapterIII.DomainRepresentatives

/-! # ANNS III.2.37. Transport of radical membership under ring maps and along an open chart -/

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

open QuotientCoherence

variable {A B : Set R.space} {D : Opens (H n)}

variable {B C : Type} [CommRing B] [CommRing C] {I : Type}

theorem map_power (q : B →+* C) {s : I → B} {J : Ideal C}
    (hs : ∀ i, q (s i) ∈ J) {z : B}
    (hz : z ∈ (Ideal.span (Set.range s)).radical) : q z ∈ J.radical := by
  have h : Ideal.span (Set.range s) ≤ Ideal.comap q J :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hs)
  obtain ⟨n,hn⟩ := hz
  exact ⟨n,by rw [← map_pow]; exact h hn⟩

theorem equiv_power (q : B ≃+* C) {s : I → B} {t : I → C}
    (hs : ∀ i, q (s i) = t i) {z : B} :
    q z ∈ (Ideal.span (Set.range t)).radical ↔
    z ∈ (Ideal.span (Set.range s)).radical := by
  refine ⟨fun hz ↦ ?_,fun hz ↦ map_power q.toRingHom (s := s) (J := Ideal.span (Set.range t))
    (fun i ↦ Ideal.subset_span ⟨i,(hs i).symm⟩) hz⟩
  have e : q.symm (q z) ∈ (Ideal.span (Set.range s)).radical :=
    map_power q.symm.toRingHom (s := t) (J := Ideal.span (Set.range s))
      (fun i ↦ Ideal.subset_span ⟨i,(q.symm_apply_eq.mpr (hs i).symm).symm⟩) hz
  rwa [RingEquiv.symm_apply_apply] at e

open LocalCoordinates

theorem open_power (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hi : ∀ p, i.val.base p ∈ U) (s : Fin m → Sections R.space U)
    (t : Sections R.space U) (p : T.space) :
    globalGerm T p (ClosedChart.pull i hi t) ∈
      (Ideal.span (Set.range fun k ↦ globalGerm T p (ClosedChart.pull i hi (s k)))).radical ↔
    germAt R (hi p) t ∈ (Ideal.span (Set.range fun k ↦ germAt R (hi p) (s k))).radical := by
  have he (a : Sections R.space U) :
      openStalk i p (germAt R (hi p) a) = globalGerm T p (ClosedChart.pull i hi a) :=
    (ClosedChart.germ_pull i hi a p).symm
  rw [← he t]
  exact equiv_power (openStalk i p) (fun k ↦ he (s k))

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
