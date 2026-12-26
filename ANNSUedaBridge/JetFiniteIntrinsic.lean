module

public import ANNSUedaBridge.JetFiniteFiniteness

/-! # ANNS IV.2.27. The intrinsic Čech topology on each finite target -/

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
open Oka.Grauert.Serre


theorem topology_equiv {E G : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup G] [Module ℂ G] (e : E ≃ₗ[ℂ] G) :
    moduleTopology ℂ E = TopologicalSpace.induced e (moduleTopology ℂ G) := by
  let _ := moduleTopology ℂ E
  let _ := moduleTopology ℂ G
  let _ : IsModuleTopology ℂ E := ⟨rfl⟩
  let _ : IsModuleTopology ℂ G := ⟨rfl⟩
  let _ := IsModuleTopology.isTopologicalAddGroup ℂ E
  let _ := IsModuleTopology.isTopologicalAddGroup ℂ G
  let w : E ≃L[ℂ] G :=
    { e with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  exact w.toHomeomorph.isInducing.eq_induced

/-- The topology on the finite jet agrees, via the closed direct image,
with the intrinsic (218) topology on the ambient quotient. -/
theorem jet_intrinsic (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (q n : ℕ) :
    jetTopology J M q n = TopologicalSpace.induced (derivedEquiv h hj hm q n)
      (CoherentCech.intrinsic h (Powers.quotient_coherent h hj hm n) q) := by
  let _ := CartanSerre.scalarModule (Powers.quotient J M n) R.scalar q
  have a := CartanSerre.finite_of_support h (Powers.quotient_coherent h hj hm n)
    (compact_support h hj hm k n) q
  rw [CoherentCech.finite_eq h (Powers.quotient_coherent h hj hm n) q a]
  exact topology_equiv (derivedEquiv h hj hm q n)

theorem proposition_2_27_target (A : ANM) [CompactSpace A.center.space]
    {F : Sh A.X} (hF : Coherent F) (q n : ℕ) :
    let _ := jetTopology A.I F q n
    FiniteDimensional ℂ (onJet A.I F q n) ∧ T2Space (onJet A.I F q n) :=
  ⟨jet_finite A.complex A.coherent hF (compact_support_of_center A) q n,
    jet_hausdorff A.complex A.coherent hF (compact_support_of_center A) q n⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
