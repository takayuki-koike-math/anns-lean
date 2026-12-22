module

public import ANNSUedaBridge.FormalIVInverseLocal
public import ANNSUedaBridge.FormalIVTraceSurjection

/-! # ANNS IV.2.14. Comparison of the models for sections of the inverse image -/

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

/-- Gamma(K,O_(n)) in the notation of the lecture notes. -/
abbrev Gamma (R : LocRingSpC) (K : Set R.space) (n : ℕ) :=
  Near.SectionsOn (stage R n) (onStage R K n)

def gammaEquiv (h : IsFormal R) (k : IsCompact K) (n : ℕ) :
    Stage R K n ≃+* Gamma R K n :=
  letI := (h.finite n).hausdorff
  (traceEquiv h k n).trans (Near.inverseEquiv (onStage_compact k n)).symm

theorem gamma_germ (h : IsFormal R) (k : IsCompact K) (n : ℕ)
    (s : Stage R K n) (x : R.space) (hx : x ∈ K) :
    Near.traceGerm (stage R n) (onStage R K n) ⟨place R n x,hx⟩
      (gammaEquiv h k n s) = finiteStalk R n (place R n x) (stageEval n x hx s) := by
  let _ := (h.finite n).hausdorff
  have t := (Near.inverseEquiv (onStage_compact k n)).apply_symm_apply (traceEquiv h k n s)
  exact congrArg (Near.ev (R := stage R n) (K := onStage R K n) (x := place R n x) hx) t

def gammaCut (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (n : ℕ) : Gamma R L n →+* Gamma R K n :=
  (gammaEquiv h k n).toRingHom.comp
    ((stageCut i n).comp (gammaEquiv h l n).symm.toRingHom)

theorem gammaCut_apply (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (n : ℕ) (a : Stage R L n) :
    gammaCut h k l i n (gammaEquiv h l n a) = gammaEquiv h k n (stageCut i n a) :=
  congrArg (fun t => gammaEquiv h k n (stageCut i n t)) ((gammaEquiv h l n).symm_apply_apply a)

theorem gammaCut_germ (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (n : ℕ) (s : Gamma R L n) (x : R.space) (hx : x ∈ K) :
    Near.traceGerm (stage R n) (onStage R K n) ⟨place R n x,hx⟩
      (gammaCut h k l i n s) =
    Near.traceGerm (stage R n) (onStage R L n) ⟨place R n x,i hx⟩ s := by
  obtain ⟨a,rfl⟩ := (gammaEquiv h l n).surjective s
  rw [gammaCut_apply]
  exact (gamma_germ h k n (stageCut i n a) x hx).trans (gamma_germ h l n a x (i hx)).symm

end Compact

end ANNS.ChapterIV.SteinLimit
