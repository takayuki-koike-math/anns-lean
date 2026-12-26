module

public import ANNSUedaBridge.JetNeighborhoodOpen

/-! # ANNS IV.2.27, IV.2.30. Refinement on open cohomology and the map to the center -/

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
variable {κ : Type} {U : ι → Opens R.space}
open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert Oka.Transfer
attribute [local instance] stageScalar stageTopology stageAdd
variable {h : IsComplexSpace R} {V : κ → Opens R.space}


open Along

theorem restrict_eq_bijective (F : AbSheaf X) (q : ℕ)
    {W T : Opens X} [T2Space (TopCat.of (W : Set X))]
    [ParacompactSpace (TopCat.of (W : Set X))] (e : W = T) :
    Function.Bijective (fun x : Along.ambient F T q => Along.restriction e.le x) := by
  subst T
  have g : (fun x : Along.ambient F W q => Along.restriction (le_refl W) x) = id := by
    funext x
    apply (Along.theta_bijective W F q).1
    exact Along.theta_res _ _ _ _
  exact g.symm ▸ Function.bijective_id

theorem class_refine (m : Coherent M) (a : Panels h J U) (b : Panels h J V)
    (q : ℕ) (r : Refinement (X:=R.space.toTopCat) U V)
    (z : CoherentCech.Classes h m U q) :
    openClass m b q (CoherentCech.restriction h m r q z) =
      Along.restriction (union_le r) (openClass m a q z) := by
  let _ := separated_open h (iSup U)
  let _ := para_open h (iSup U)
  let _ := separated_open h (iSup V)
  let _ := para_open h (iSup V)
  rw [openClass,AddEquiv.trans_apply,CoherentCech.natural,
    ambientEquiv_refine (onUnion m a) (onUnion m b)]
  rfl

theorem class_bijective (m : Coherent M) (a : Panels h J U) (b : Panels h J V)
    (q : ℕ) (r : Refinement (X:=R.space.toTopCat) U V) (e : iSup V = iSup U) :
    Function.Bijective (CoherentCech.restriction h m r q) := by
  let f := fun x : Along.ambient ((additive R).obj M) (iSup U) q =>
    Along.restriction e.le x
  have t : ⇑(CoherentCech.restriction h m r q) =
      (openClass m b q).symm ∘ f ∘ (openClass m a q) := by
    funext x
    exact (openClass m b q).eq_symm_apply.mpr (class_refine m a b q r x)
  rw [t]
  let _ := separated_open h (iSup V)
  let _ := para_open h (iSup V)
  exact (openClass m b q).symm.bijective.comp
    ((restrict_eq_bijective _ q e).comp (openClass m a q).bijective)

theorem leg_refine (m : Coherent M) (a : Panels h J U) (b : Panels h J V)
    (q : ℕ) (r : Refinement (X:=R.space.toTopCat) U V)
    (z : CoherentCech.Classes h m U q) :
    leg b m q (CoherentCech.restriction h m r q z) = leg a m q z := by
  rw [← openClass_leg,← openClass_leg,class_refine m a b q r]
  exact Along.theta_res _ _ _ _

end JetCohomology
end ANNS.ChapterIV.SteinLimit
