module

public import ANNSUedaBridge.FormalIVVanishing
public import Oka.GodementExact

/-! # ANNS IV.2.16. Functorial flabby embedding and simultaneous pointwise lifts -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 465000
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

namespace Vanishing

open Oka.Grauert

abbrev weight (R : LocRingSpC) :
    ℂ →+* Oka.Transfer.Coeff (ComplexGeometry.structureSheaf R) ⊤ := R.scalar

abbrev loose (M : Sh R) : Sh R := Godement.sheaf (R := ComplexGeometry.structureSheaf R) (weight R) M

abbrev germs (M : Sh R) : M ⟶ loose M := Godement.insert (R := ComplexGeometry.structureSheaf R) (weight R) M

abbrev rest (M : Sh R) : Sh R := cokernel (germs M)
abbrev residue (M : Sh R) : loose M ⟶ rest M := cokernel.π (germs M)
abbrev triple (M : Sh R) : ShortComplex (Sh R) := Godement.row (R := ComplexGeometry.structureSheaf R) (weight R) M

theorem triple_exact (M : Sh R) : (triple M).ShortExact := Godement.row_exact (R := ComplexGeometry.structureSheaf R) (weight R) M

theorem loose_flabby (M : Sh R) : Flabby (loose M) := Godement.flasque (R := ComplexGeometry.structureSheaf R) (weight R) M

abbrev looseMap (f : M ⟶ N) : loose M ⟶ loose N := Godement.map (R := ComplexGeometry.structureSheaf R) (weight R) f

theorem loose_onto (f : M ⟶ N) [Epi f] (U : Opens R.space) :
    Surjective ((looseMap f).val.app (op U)) :=
  (Godement.short (R := ComplexGeometry.structureSheaf R) (weight R)
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance) U).2.2


theorem lift_residue (a : AcyclicOn M U) :
    Surjective ((residue M).val.app (op U)) :=
  lift (triple_exact M) a

theorem rest_acyclic (a : AcyclicOn M U) : AcyclicOn (rest M) U :=
  quotient (triple_exact M) a (by_flabby (loose_flabby M) U)

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
