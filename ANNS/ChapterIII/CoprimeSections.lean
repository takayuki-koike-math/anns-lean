module

public import ANNS.ChapterIII.CoprimeLocus

/-! # ANNS III.2.64. Coprimality persists on a neighbourhood of a point of any open set -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

def stalkOn (R : LocRingSpC) {U : Opens R.space} (p : U) :
    LocalRing R p.val ≃+* LocalRing (R.restrict U) p := by
  have : LocallyRingedSpace.IsOpenImmersion (LocRingSpC.inclusion R U).val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  exact openStalk (LocRingSpC.inclusion R U) p

def onOpen (R : LocRingSpC) {U : Opens R.space} (s : Sections R.space U) :
    Family (R.restrict U) :=
  Family.ofSection _ (ClosedChart.pull (LocRingSpC.inclusion R U) (U := U)
    (fun (p : U) ↦ p.property) s)

theorem stalkOn_eq (s : Sections R.space U) (p : U) :
    (onOpen R s).germ p = stalkOn R p (germAt R p.property s) :=
  ClosedChart.germ_pull (LocRingSpC.inclusion R U) (U := U) (fun (p : U) ↦ p.property) s p

theorem regular_iff (h : IsComplexManifold R) {s : Sections R.space U} :
    Regular R s ↔ ∀ p : U, germAt R p.property s ≠ 0 := by
  apply forall_congr'
  intro p
  let := ((corollary_2_5 h).2 p.val).2.1
  exact mem_nonZeroDivisors_iff_ne_zero

theorem onOpen_ne (h : IsComplexManifold R) {s : Sections R.space U} (hs : Regular R s) :
    NonvanishingGerms (onOpen R s) := by
  intro p
  change (onOpen R s).germ (show U from p) ≠ 0
  rw [stalkOn_eq,map_ne_zero_iff _ (stalkOn R _).injective]
  exact (regular_iff h).mp hs _

theorem transport_coprime {S T : Type} [CommRing S] [CommRing T] (e : S ≃+* T) {a b : S} :
    IsRelPrime (e a) (e b) ↔ IsRelPrime a b := by
  refine ⟨IsRelPrime.of_map e,fun hr ↦ IsRelPrime.of_map e.symm ?_⟩
  simpa using hr

theorem coprime_near (h : IsComplexManifold R) {a b : Sections R.space U}
    (ha : Regular R a) (hb : Regular R b) (hx : x ∈ U)
    (hc : IsRelPrime (germAt R hx a) (germAt R hx b)) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, IsRelPrime (germAt R hy a) (germAt R hy b) := by
  let p : U := ⟨x,hx⟩
  have hr : IsRelPrime ((onOpen R a).germ p) ((onOpen R b).germ p) := by
    rw [stalkOn_eq,stalkOn_eq,transport_coprime]; exact hc
  have ht := coprime_open (example_2_3_open h U) (onOpen_ne h ha) (onOpen_ne h hb) hr
  rw [← nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hx)]
  refine (eventually_nhds_subtype_iff (U : Set R.space) p (fun y ↦ ∀ hy : y ∈ U,
    IsRelPrime (germAt R hy a) (germAt R hy b))).mp ?_
  filter_upwards [ht] with y hy
  intro _
  change IsRelPrime ((onOpen R a).germ y) ((onOpen R b).germ y) at hy
  rwa [stalkOn_eq,stalkOn_eq,transport_coprime] at hy

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
