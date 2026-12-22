module

public import ANNSUedaBridge.FormalIVSteinStages
public import ANNSUedaBridge.FormalIVGammaLimit

/-! # ANNS IV.2.14. Separation, completeness and the quotient with the actual inverse-image sections -/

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

variable {h : IsFormal R}

theorem defining_eq (h : IsFormal R) (k : IsCompact K) :
    defining R K = RingHom.ker (project h k 0) := by
  refine Ideal.ext fun s => ?_
  rw [defining,RingHom.mem_ker,RingHom.mem_ker,project_apply]
  exact (gammaEquiv h k 0).map_eq_zero_iff.symm

namespace HasSteinBasis
variable (a : HasSteinBasis h K)

theorem project_kernel (n : ℕ) :
    RingHom.ker (project h a.compact n) = defining R K ^ (n+1) := by
  rw [← a.kernels n]
  refine Ideal.ext fun s => ?_
  rw [RingHom.mem_ker,RingHom.mem_ker,project_apply]
  exact (gammaEquiv h a.compact n).map_eq_zero_iff

theorem project_onto (n : ℕ) : Surjective (project h a.compact n) :=
  (gammaEquiv h a.compact n).surjective.comp (a.truncate_onto n)

def quotient (a : HasSteinBasis h K) (n : ℕ) :
    B R K ⧸ defining R K ^ (n+1) ≃+* Gamma R K n :=
  (Ideal.quotEquivOfEq (a.project_kernel n).symm).trans
    ((project h a.compact n).quotientKerEquivOfSurjective (a.project_onto n))

theorem quotient_mk (n : ℕ) (s : B R K) :
    a.quotient n (Ideal.Quotient.mk _ s) = project h a.compact n s := rfl

/-- The adic conclusions require no finiteness assumption on the ring at order zero. -/
theorem adic :
    IsAdicComplete (defining R K) (B R K) ∧
    ∀ n : ℕ, ∃ e : B R K ⧸ defining R K ^ (n+1) ≃+* Gamma R K n,
      ∀ s : B R K, e (Ideal.Quotient.mk _ s) = project h a.compact n s :=
  ⟨a.complete,fun n => ⟨a.quotient n,a.quotient_mk n⟩⟩

end HasSteinBasis
end Compact

end ANNS.ChapterIV.SteinLimit
