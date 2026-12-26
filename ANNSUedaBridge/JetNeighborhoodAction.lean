module

public import ANNSUedaBridge.JetNeighborhoodCohomology

/-! # ANNS IV.2.27, IV.2.30. The action on the open Ext groups is induced by complex constants -/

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


open CategoryTheory.Abelian

theorem result_map {W : ι → Opens X} {Z : Set X} {E G : AbSheaf X} (w : Z ⊆ (iSup W : Opens X))
    (f : E ⟶ G) (q : ℕ) (x : Hc E W q) :
    Along.result W w (hm W f q x) =
      Sheaf.H.map (Trace.map Z f) q (Along.result W w x) := by
  unfold Along.result
  rw [FrechetCech.onCoh_natural,kappa_natural]

variable (m : Coherent M) (q : ℕ) (P : ChartFamily h J)

theorem openClass_smul (z : ℂ) (x : stageGroup m q P) :
    openClass m P.data q (z • x) =
      (openClass m P.data q x).comp (Ext.mk₀ (mult M (R.scalar z))) (add_zero q) := by
  let _ := separated_open h P.area
  let _ := para_open h P.area
  let _ := CoherentCech.models h m
  have t : CoherentCech.ordered h m P.sets q (z • x) =
      hm P.sets (mult M (R.scalar z)) q (CoherentCech.ordered h m P.sets q x) :=
    Cech.smul_ordered (X:=OkaSpace.analytic h) M P.sets q z x
  apply (Along.theta_bijective P.area ((additive R).obj M) q).1
  rw [Along.theta_map]
  have e := Along.ambientEquiv_theta (n:=q) (onUnion m P.data)
  change Along.theta (X:=R.space.toTopCat) (V:=iSup P.sets) (Z:=(iSup P.sets : Opens R.space))
    (Set.Subset.refl _) _ _ _ = _
  unfold openClass
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,e,e,t,result_map]

/-- The scalar action transported by the open Čech comparison agrees
with the canonical action of the global complex constants on Ext. -/
theorem openScalar_apply (z : ℂ) (x : openH M q P) :
    let _ := openScalar m q P
    z • x = x.comp (Ext.mk₀ (mult M (R.scalar z))) (add_zero q) := by
  let _ := openScalar m q P
  obtain ⟨y,rfl⟩ := (openClass m P.data q).surjective x
  let e := ((openClass m P.data q).symm.linearEquiv ℂ).symm
  change z • e y = _
  rw [← map_smul]
  exact openClass_smul m q P z y

end JetCohomology
end ANNS.ChapterIV.SteinLimit
