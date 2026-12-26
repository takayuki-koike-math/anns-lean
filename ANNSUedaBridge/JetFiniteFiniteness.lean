module

public import ANNSUedaBridge.JetFiniteScalars

/-! # ANNS IV.2.27. Compact support and Cartan–Serre in every degree -/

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


attribute [local instance] globalModule

variable {J : DefiningIdeal R} (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)

def ambientEquiv (q n : ℕ) :
    onJet J M q n ≃ₗ[ℂ] globalH (Powers.quotient J M n) q := by
  let _ := h.hausdorff
  let _ : T2Space J.base := inferInstanceAs (T2Space J.support)
  let _ := Powers.finite_pull h hj hm n
  let _ := Powers.finite_push h hj hm n
  let Q := Powers.quotient J M n
  exact ((restrictionEquiv J Q q).trans (directEquiv J Q q)).trans (unitEquiv J Q q).symm

def derivedEquiv (q n : ℕ) :
    let _ := CartanSerre.scalarModule (Powers.quotient J M n) R.scalar q
    onJet J M q n ≃ₗ[ℂ] CartanSerre.cohomology R (Powers.quotient J M n) q :=
  let _ := CartanSerre.scalarModule (Powers.quotient J M n) R.scalar q
  (ambientEquiv h hj hm q n).trans
    (CartanSerre.linearComparison (Powers.quotient J M n) R.scalar q).symm

include h hj hm

theorem jet_finite (k : IsCompact J.support) (q n : ℕ) :
    FiniteDimensional ℂ (onJet J M q n) := by
  let _ := CartanSerre.scalarModule (Powers.quotient J M n) R.scalar q
  have := CartanSerre.finite_of_support h (Powers.quotient_coherent h hj hm n)
    (compact_support h hj hm k n) q
  exact Module.Finite.equiv (derivedEquiv h hj hm q n).symm

abbrev jetTopology (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :=
  moduleTopology ℂ (onJet J M q n)

theorem jet_hausdorff (k : IsCompact J.support) (q n : ℕ) :
    let _ := jetTopology J M q n
    T2Space (onJet J M q n) := by
  have := jet_finite h hj hm k q n
  exact CartanSerre.module_hausdorff _

end JetCohomology
end ANNS.ChapterIV.SteinLimit
