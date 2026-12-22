module

public import ANNS.ChapterIII.RegularSliceTransversality
public import ANNS.ChapterIII.UniqueLocalPrime

/-! # ANNS III.2.99. Every active component is transverse and has its ordinary order on almost all lines -/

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

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal

variable {F : Along.Family R} {P Q : Component R}

theorem countable_active (D : Divisor R) (K : CompactExhaustion R.space) :
    {P : Component R | D.val P ≠ 0}.Countable := by
  apply (Set.countable_iUnion (fun j ↦ (on_compact D (K.isCompact j)).countable)).mono
  intro Q hq
  obtain ⟨z,hz⟩ := Q.nonempty
  obtain ⟨j,hj⟩ := K.exists_mem z
  exact mem_iUnion.mpr ⟨j,hq,z,hz,hj⟩

def OrdinarySlice (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (q : R.space) (L : H n →L[ℂ] H (n-1)) (F : Along.Family R) (t : Model (n-1)) : Prop :=
  ∀ P : Component R,amount F P ≠ 0 →
    ∀ x ∈ P.val ∩ (a.coord q).source,base L (a.coord q x) = t → Ordinary h a q L F P x

variable {h a C K}

theorem ordinary_slices (hf : NonvanishingGerms F) {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀)
    (q : R.space) (L : H n →L[ℂ] H (n-1)) :
    ∀ᵐ t ∂(volume : Measure (Model (n-1))),OrdinarySlice h a q L F t := by
  obtain ⟨G,hG,_⟩ := ht
  let I := {P : Component R | amount F P ≠ 0}
  have hc : I.Countable := countable_active (zeroDivisor h hf) K
  let := hc.to_subtype
  have he (P : I) : ∀ᵐ t ∂(volume : Measure (Model (n-1))),
      ∀ x ∈ P.val.val ∩ (a.coord q).source,base L (a.coord q x) = t →
        Ordinary h a q L F P.val x := by
    obtain ⟨ha₀,hp,_⟩ := (hG.integral P.val P.property).formula
    obtain ⟨ha,_,hd⟩ := proper_exceptional (hyper h P.val) P.val.property.2.1
      (exponent_cast h hf P.val)
    exact RegularIntegration.transverse_ae h a ha₀ hp q L ha hd
  exact (ae_all_iff.mpr he).mono (fun _ ht P hp ↦ ht ⟨P,hp⟩)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
