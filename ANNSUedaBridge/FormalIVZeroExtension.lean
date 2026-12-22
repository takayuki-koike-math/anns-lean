module

public import ANNSUedaBridge.FormalIVGermsRow

/-! # ANNS IV.2.16. Extension by zero of discontinuous families, natural in the module -/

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

abbrev values (M : Sh R) (U : Opens R.space) :=
  Godement.sections (R := ComplexGeometry.structureSheaf R) (weight R) M U

def extend (M : Sh R) (U : Opens R.space) (s : Coherence.Sec (loose M) V) :
    Coherence.Sec (loose M) U :=
  (values M U).symm (fun x => if h : x.val ∈ V then values M V s ⟨x.val,h⟩ else 0)

theorem extend_cut (M : Sh R) (i : V ≤ U) (s : Coherence.Sec (loose M) V) :
    Coherence.cut (loose M) i (extend M U s) = s := by
  apply (values M V).injective
  funext x
  change (if h : x.val ∈ V then values M V s ⟨x.val,h⟩ else 0) = values M V s x
  rw [dite_eq_left x.property]

theorem extend_map (f : M ⟶ N) (U : Opens R.space) (s : Coherence.Sec (loose M) V) :
    (looseMap f).val.app (op U) (extend M U s) =
      extend N U ((looseMap f).val.app (op V) s) := by
  apply (values N U).injective
  funext x
  let g := ComplexStalk.morph (S := ComplexGeometry.structureSheaf R) (weight R) x.val f
  change g (if h : x.val ∈ V then values M V s ⟨x.val,h⟩ else 0) =
    if h : x.val ∈ V then g (values M V s ⟨x.val,h⟩) else 0
  split
  · rfl
  exact map_zero _

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
