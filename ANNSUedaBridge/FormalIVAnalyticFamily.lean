module

public import ANNSUedaBridge.FormalIVSequenceRecovery
public import ANNSUedaBridge.FormalIVBaseChange

/-! # ANNS IV.2.16. Inverse systems of coherent modules over the analytic thickenings -/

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

/-- Objects live on the finite analytic spaces. The direct images put
their transition maps in one category of modules on the same base. -/
structure AnalyticFamily (R : LocRingSpC) where
  obj : ∀ n : ℕ, Sh (stage R n)
  down : ∀ {n m : ℕ}, n ≤ m → (extension R m (obj m) ⟶ extension R n (obj n))
  refl : ∀ n, down (le_refl n) = 𝟙 _
  comp : ∀ {i j k} (d : i ≤ j) (e : j ≤ k), down e ≫ down d = down (d.trans e)

namespace AnalyticFamily
variable (E : AnalyticFamily R)

def system : StageSystem R where
  obj i := extension R i.unop (E.obj i.unop)
  map f := E.down f.unop.le
  map_id i := E.refl i.unop
  map_comp f g := (E.comp g.unop.le f.unop.le).symm

abbrev sectionsLimit : Sh R := limit E.system

abbrev project (n : ℕ) : E.sectionsLimit ⟶ extension R n (E.obj n) :=
  Sequence.leg E.system n

/-- The base-change map over the formal structure sheaf. -/
abbrev change (d : n ≤ m) : onStage (extension R m (E.obj m)) n ⟶ E.obj n :=
  onQuotient (E.down d)

def Changes : Prop := ∀ {n m} (d : n ≤ m), IsIso (E.change d)

theorem changes_iff : E.Changes ↔ ∀ {n m} (d : n ≤ m), QuotientMap n (E.down d) :=
  ⟨fun q _ _ d => (onQuotient_iff _).mp (q d),
    fun q _ _ d => (onQuotient_iff _).mpr (q d)⟩

theorem quotient (h : IsFormal R) (k : ∀ n, Coherent (E.obj n)) (b : E.Changes) :
    QuotientSystem E.system where
  coherent n := extension_coherent h n (E.obj n) (k n)
  epi d := (E.changes_iff.mp b d).1
  zero d := (E.changes_iff.mp b d).2

end AnalyticFamily

end FormalModules

end ANNS.ChapterIV.SteinLimit
