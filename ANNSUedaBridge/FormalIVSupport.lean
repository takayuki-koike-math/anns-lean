module

public import ANNSUedaBridge.FormalIVJetStalk

/-! # ANNS IV.2.14. Support of a finite thickening and compact sets -/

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

def topEquiv (R : LocRingSpC) (n : ℕ) : R.space ≃ₜ (stage R n).space where
  toFun := place R n
  invFun := fun y : (thick (ideal R) n).base => y.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtypeVal

def onStage (R : LocRingSpC) (K : Set R.space) (n : ℕ) : Set (stage R n).space :=
  {p : (thick (ideal R) n).base | p.val ∈ K}

theorem onStage_image (R : LocRingSpC) (K : Set R.space) (n : ℕ) :
    onStage R K n = topEquiv R n '' K := by
  refine Subset.antisymm ?_ ?_
  · intro p hp
    exact ⟨(topEquiv R n).symm p,hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hp

theorem onStage_compact (k : IsCompact K) (n : ℕ) : IsCompact (onStage R K n) := by
  rw [onStage_image]
  exact k.image (topEquiv R n).continuous

theorem onStage_mono (i : K ⊆ L) (n : ℕ) : onStage R K n ⊆ onStage R L n :=
  fun _ h => i h

theorem base_hausdorff (h : IsFormal R) : T2Space R.space := by
  let _ := (h.finite 0).hausdorff
  exact (topEquiv R 0).symm.t2Space

def upOpen (R : LocRingSpC) (n : ℕ) (V : Opens (stage R n).space) : Opens R.space :=
  ⟨(topEquiv R n) ⁻¹' V,V.isOpen.preimage (topEquiv R n).continuous⟩

theorem onStage_open (R : LocRingSpC) (n : ℕ) (V : Opens (stage R n).space) :
    (thick (ideal R) n).pre (upOpen R n V) = V := rfl

end Compact

end ANNS.ChapterIV.SteinLimit
