module

public import ANNSUedaBridge.FormalIVProductRows
public import ANNSUedaBridge.FormalModuleLevels

/-! # ANNS IV.2.16. Coherent reductions and their stalks on the original space -/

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
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Constraint

abbrev tail (M : Sh R) (n : ℕ) := Powers.obj (ideal R) M n
abbrev level (M : Sh R) (n : ℕ) := Powers.quotient (ideal R) M n
abbrev projection (M : Sh R) (n : ℕ) : M ⟶ level M n := Powers.proj (ideal R) M n
abbrev transition (M : Sh R) (d : m ≤ n) : level M n ⟶ level M m :=
  Powers.down (ideal R) M d

theorem tail_coherent (h : IsFormal R) (k : Coherent M) (n : ℕ) :
    Coherent (tail M n) :=
  (product_rows h k.1 n).coherent k

theorem level_coherent (h : IsFormal R) (k : Coherent M) (n : ℕ) :
    Coherent (level M n) :=
  (coherent_iff_oka _).mpr (Oka.Grauert.cokernel_coherent (Powers.inc (ideal R) M n)
    (isFiniteType_of_local (tail_coherent h k n).1) ((coherent_iff_oka _).mp k))

theorem projection_zero (h : IsFormal R) (k : LocallyFinitelyGenerated M) (n : ℕ)
    (z : At M x) :
    atMap (projection M n) x z = 0 ↔ z ∈ part ((ideal R).atPoint x) (At M x) n := by
  have g := Constraint.range _ (product_rows h k n).locality x
  change _ ↔ z ∈ Powers.condition (ideal R) M n x
  rw [← g]
  exact exactAt (Powers.short (ideal R) M n).exact x z

theorem level_killed (h : IsFormal R) (k : LocallyFinitelyGenerated M) (n : ℕ)
    (x : R.space) : part ((ideal R).atPoint x) (At (level M n) x) n = ⊥ :=
  part_eq_bot _ (at_surjective (projection M n) x) fun z => (projection_zero h k n z).mpr

def levelEquiv (h : IsFormal R) (k : LocallyFinitelyGenerated M) (n : ℕ)
    (x : R.space) :
    (At M x ⧸ part ((ideal R).atPoint x) (At M x) n) ≃ₗ[LocalRing R x] At (level M n) x :=
  let f := atMap (projection M n) x
  let e : part ((ideal R).atPoint x) (At M x) n = LinearMap.ker f :=
    Submodule.ext fun z => (projection_zero h k n z).symm
  (Submodule.quotEquivOfEq _ _ e).trans
    (LinearMap.quotKerEquivOfSurjective f (at_surjective _ _))

theorem levelEquiv_mk (h : IsFormal R) (k : LocallyFinitelyGenerated M) (n : ℕ)
    (z : At M x) :
    levelEquiv h k n x (ModuleTower.reduce ((ideal R).atPoint x) (At M x) n z) =
      atMap (projection M n) x z := rfl

end FormalModules

end ANNS.ChapterIV.SteinLimit
