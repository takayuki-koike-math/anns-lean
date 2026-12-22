module

public import ANNSUedaBridge.FormalIVFiniteBridge
public import ANNSUedaBridge.FormalIVSteinIdeal

/-! # ANNS IV.2.14. Compact subsets admitting Stein neighbourhoods at every finite order -/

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

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

open JetStage
variable {h : IsFormal R}

/-- This condition omits semianalyticity. The latter is needed for
Noetherianity of the reduced algebra. -/
def HasSteinBasis (h : IsFormal R) (K : Set R.space) : Prop :=
  ∀ n, Near.SteinAround (h.finite n) (onStage R K n)

namespace HasSteinBasis
variable (a : HasSteinBasis h K)
include a

theorem compact : IsCompact K := by
  have t := (a 0).compact
  rw [onStage_image] at t
  exact (topEquiv R 0).isCompact_image.mp t

theorem onto {m n : ℕ} (e : m ≤ n) : Surjective (recut R K e) :=
  recut_onto h a.compact e ((a n).jets_onto m)

theorem finite_kernel {m n : ℕ} (e : m ≤ n) :
    RingHom.ker (recut R K e) =
    RingHom.ker (recut R K (Nat.zero_le n)) ^ (m+1) :=
  recut_kernel_power h a.compact e ((a n).ideal_power (Intrinsic.coherent (h.finite n)) _)

theorem laws : FiniteLaws R K where
  onto _ := a.onto _
  kernel := fun e => a.finite_kernel e

theorem finite : (RingHom.ker (recut R K (Nat.zero_le 1))).FG :=
  first_finite h a.compact ((a 1).ideal_finite (Intrinsic.coherent (h.finite 1)))

theorem input (n : IsNoetherianRing (Traces R K 0)) : FiniteInput R K :=
  ⟨a.laws,stage_noetherian h a.compact 0 n,a.finite⟩

theorem kernels (m : ℕ) : RingHom.ker (truncate R K m) = defining R K ^ (m+1) := by
  let e := compatible a.laws
  have hd : (layers a.laws).ideal.map e.symm = defining R K := by
    rw [Ideal.map_symm]
    rfl
  rw [← hd,← Ideal.map_pow,← (layers a.laws).kernel a.finite,Ideal.map_symm]
  rfl

theorem complete : IsAdicComplete (defining R K) (B R K) := by
  let e := compatible a.laws
  have hd : (layers a.laws).ideal.map e.symm = defining R K := by
    rw [Ideal.map_symm]
    rfl
  rw [← hd,IsAdicComplete.congr_ringEquiv]
  exact (layers a.laws).complete a.finite

theorem truncate_onto (n : ℕ) : Surjective (truncate R K n) := by
  intro y
  obtain ⟨s,hs⟩ := (layers a.laws).ev_surjective n y
  exact ⟨(compatible a.laws).symm s,hs⟩

end HasSteinBasis
end Compact

end ANNS.ChapterIV.SteinLimit
