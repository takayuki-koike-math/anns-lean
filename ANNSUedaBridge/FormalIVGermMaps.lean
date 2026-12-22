module

public import ANNSUedaBridge.FormalIVGermsRow

/-! # ANNS IV.2.16. Exactness on sections at the term of discontinuous families -/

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

namespace Vanishing

open Oka.Grauert

abbrev restMap (f : M ⟶ N) : rest M ⟶ rest N := (Godement.arrow (R := ComplexGeometry.structureSheaf R) (weight R) f).τ₃

theorem germs_natural (f : M ⟶ N) :
    f ≫ germs N = germs M ≫ looseMap f := (Godement.natural (R := ComplexGeometry.structureSheaf R) (weight R) f).symm

theorem residue_natural (f : M ⟶ N) :
    looseMap f ≫ residue N = residue M ≫ restMap f :=
  (Godement.arrow (R := ComplexGeometry.structureSheaf R) (weight R) f).comm₂₃

theorem enter_injective (M : Sh R) (U : Opens R.space) :
    Injective ((germs M).val.app (op U)) := Godement.injective (R := ComplexGeometry.structureSheaf R) (weight R) M U

theorem residue_zero (s : Coherence.Sec M U) :
    (residue M).val.app (op U) ((germs M).val.app (op U) s) = 0 :=
  congrArg (fun f : M ⟶ rest M => f.val.app (op U) s) (cokernel.condition (germs M))

theorem factor {z : Coherence.Sec (loose M) U} (b : (residue M).val.app (op U) z = 0) :
    ∃ s : Coherence.Sec M U, (germs M).val.app (op U) s = z := by
  have e := under_exact (triple_exact M)
  exact TopCat.Sheaf.sections_exact_of_left_exact e.exact e.mono_f z b

theorem germs_apply (f : M ⟶ N) (s : Coherence.Sec M U) :
    (germs N).val.app (op U) (f.val.app (op U) s) =
      (looseMap f).val.app (op U) ((germs M).val.app (op U) s) :=
  congrArg (fun g : M ⟶ loose N => g.val.app (op U) s) (germs_natural f)

theorem residue_apply (f : M ⟶ N) (s : Coherence.Sec (loose M) U) :
    (residue N).val.app (op U) ((looseMap f).val.app (op U) s) =
      (restMap f).val.app (op U) ((residue M).val.app (op U) s) :=
  congrArg (fun g : loose M ⟶ rest N => g.val.app (op U) s) (residue_natural f)

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
