module

public import ANNSUedaBridge.JetKernelDetection
public import ANNSUedaBridge.JetKernelCompletion

/-! # ANNS IV.2.29. The formal kernel as a complex subspace and equation (284) -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}


attribute [local instance] centerModule jetModule formalModule

/-- Definition IV.2.29. The kernel of the actual restriction to the completion. -/
def Kfor (J : DefiningIdeal R) (M : Sh R) (q : ℕ) : Submodule ℂ (onCenter J M q) :=
  LinearMap.ker (rhoHatLinear J M q)

def jetKernel (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) : Submodule ℂ (onCenter J M q) :=
  LinearMap.ker (rhoLinear J M q n)

variable {q : ℕ}

theorem mem_Kfor (x : onCenter J M q) :
    x ∈ Kfor J M q ↔ rhoHat J M q x = 0 := Iff.rfl

theorem mem_jetKernel (x : onCenter J M q) :
    x ∈ jetKernel J M q n ↔ rho J M q n x = 0 := Iff.rfl

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X}
    (hF : Coherent F) (q : ℕ)
include hF

/-- Equation (284), as an equality of complex subspaces for every q. -/
theorem equation_284 :
    Kfor A.I F q = ⨅ n, jetKernel A.I F q n := by
  apply Submodule.ext
  intro x
  rw [Submodule.mem_iInf]
  exact rhoHat_zero_iff A hF q x

theorem definition_2_29 :
    LinearMap.ker (rhoHatLinear A.I F q) = ⨅ n, LinearMap.ker (rhoLinear A.I F q n) :=
  equation_284 A hF q

theorem mem_Kfor_iff (x : onCenter A.I F q) :
    x ∈ Kfor A.I F q ↔ ∀ n, rhoLinear A.I F q n x = 0 :=
  rhoHat_zero_iff A hF q x

theorem Kfor_le (n : ℕ) : Kfor A.I F q ≤ jetKernel A.I F q n := by
  rw [equation_284 A hF q]
  exact iInf_le _ n

end JetCohomology
end ANNS.ChapterIV.SteinLimit
