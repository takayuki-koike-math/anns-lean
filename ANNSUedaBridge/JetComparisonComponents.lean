module

public import ANNSUedaBridge.JetFiniteIntrinsic

/-! # ANNS IV.2.28. Linear transition maps and linear formal coefficients -/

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



attribute [local instance] globalModule

abbrev truncation (J : DefiningIdeal R) (M : Sh R) (q : ℕ) (d : m ≤ n) :
    onJet J M q n →ₗ[ℂ] onJet J M q m :=
  centerMap J (Powers.down J M d) q

/-- Projective limit as the submodule of compatible tuples in the product. -/
def compatible (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    Submodule ℂ (∀ n, onJet J M q n) where
  carrier := {x | ∀ i j (d : i ≤ j), truncation J M q d (x j) = x i}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' {x y} a b i j d := by
    rw [Pi.add_apply,Pi.add_apply,map_add,a i j d,b i j d]
  smul_mem' z x a i j d := by
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,a i j d]

variable (A : ANM) {F : Sh A.X} (hF : Coherent F)

def formalCoefficient (q n : ℕ) : onFormal A.I F q →ₗ[ℂ] onJet A.I F q n := by
  let _ := Powers.finite_pull A.complex A.coherent hF n
  let e := restrictionEquiv A.I (Powers.quotient A.I F n) q
  let f := globalLinear (morphism A.I (Powers.proj A.I F n)) q
  exact e.symm.toLinearMap.comp f

theorem formalCoefficient_apply (q n : ℕ) (x : onFormal A.I F q) :
    formalCoefficient A hF q n x = coefficient A hF q n x := by
  let _ := Powers.finite_pull A.complex A.coherent hF n
  let e := restrictionEquiv A.I (Powers.quotient A.I F n) q
  let f := globalLinear (morphism A.I (Powers.proj A.I F n)) q
  apply e.injective
  change e (e.symm (f x)) = _
  rw [LinearEquiv.apply_symm_apply]
  let p := (Powers.analyticCone A.complex A.coherent hF).π.app (op n)
  have t := Sheaf.H.map_comp_apply p (restrictionMap A.I (Powers.quotient A.I F n)) x
  exact (congrArg (fun a => Sheaf.H.map a q x)
    (Powers.analytic_projection A.complex A.coherent hF n).symm).trans t

end JetCohomology
end ANNS.ChapterIV.SteinLimit
