module

public import ANNSUedaBridge.FormalIVStageRings
public import ANNSUedaBridge.FormalIVFlatRestriction
public import Mathlib.RingTheory.AdicCompletion.Topology

/-! # ANNS IV.2.14. Complete rings on actual subspaces, conditional on their finite analytic properties -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

def defining (R : LocRingSpC) (K : Set R.space) : Ideal (B R K) :=
  RingHom.ker (truncate R K 0)

/-- Analytic finiteness is needed only for the first two thickenings here. -/
structure FiniteInput (R : LocRingSpC) (K : Set R.space) : Prop extends FiniteLaws R K where
  noeth : IsNoetherianRing (Stage R K 0)
  finite : (RingHom.ker (recut R K (Nat.zero_le 1))).FG

namespace FiniteInput
variable (a : FiniteInput R K)
include a

theorem noetherian : IsNoetherianRing (B R K) := by
  have := a.noeth
  have := (layers a.toFiniteLaws).noetherian a.finite
  exact isNoetherianRing_of_ringEquiv _ (compatible a.toFiniteLaws).symm

theorem ideals :
    (layers a.toFiniteLaws).ideal.map (compatible a.toFiniteLaws).symm = defining R K := by
  rw [Ideal.map_symm]
  rfl

theorem kernels (n : ℕ) : RingHom.ker (truncate R K n) = defining R K ^ (n+1) := by
  rw [← a.ideals, ← Ideal.map_pow, ← (layers a.toFiniteLaws).kernel a.finite,Ideal.map_symm]
  rfl

theorem complete : IsAdicComplete (defining R K) (B R K) := by
  rw [← a.ideals,IsAdicComplete.congr_ringEquiv]
  exact (layers a.toFiniteLaws).complete a.finite

theorem surjective (n : ℕ) : Surjective (truncate R K n) := by
  intro y
  obtain ⟨s,hs⟩ := (layers a.toFiniteLaws).ev_surjective n y
  exact ⟨(compatible a.toFiniteLaws).symm s,hs⟩

def reduction (b : FiniteInput R K) (n : ℕ) :
    B R K ⧸ defining R K ^ (n+1) ≃+* Stage R K n :=
  (Ideal.quotEquivOfEq (b.kernels n).symm).trans
    ((truncate R K n).quotientKerEquivOfSurjective (b.surjective n))

theorem reduction_mk (n : ℕ) (s : B R K) :
    a.reduction n (Ideal.Quotient.mk _ s) = truncate R K n s := rfl

theorem flat (b : FiniteInput R L) (i : K ⊆ L)
    (level : ∀ n, (stageCut i n).Flat) : (cut i).Flat := by
  have := a.noeth
  have := b.noeth
  let e := compatible b.toFiniteLaws
  let d := compatible a.toFiniteLaws
  let g := restrictLayers b.toFiniteLaws a.toFiniteLaws i
  have he : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  have hd : d.symm.toRingHom.Flat := RingHom.Flat.of_bijective d.symm.bijective
  have h := (he.comp (g.flat_of_finite b.finite a.finite level)).comp hd
  exact h
end FiniteInput
end Compact

end ANNS.ChapterIV.SteinLimit
