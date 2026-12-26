module

public import ANNSUedaBridge.JetComparisonLinear
public import ANNSUedaBridge.JetComparisonNatural

/-! # ANNS IV.2.28. The linear comparison commutes with morphisms of coherent representatives -/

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

def formalMap (J : DefiningIdeal R) (f : M ⟶ N) (q : ℕ) :
    onFormal J M q →ₗ[ℂ] onFormal J N q := globalLinear (morphism J f) q

def finiteMap (J : DefiningIdeal R) (f : M ⟶ N) (q n : ℕ) :
    onJet J M q n →ₗ[ℂ] onJet J N q n := centerMap J (jetMap J f n) q

theorem finiteMap_down (J : DefiningIdeal R) (f : M ⟶ N) (q : ℕ) (d : m ≤ n)
    (x : onJet J M q n) :
    truncation J N q d (finiteMap J f q n x) =
      finiteMap J f q m (truncation J M q d x) :=
  (ConcreteCategory.congr_hom ((inducedJets J f q).naturality (homOfLE d).op) x).symm

def compatibleMap (J : DefiningIdeal R) (f : M ⟶ N) (q : ℕ) :
    compatible J M q →ₗ[ℂ] compatible J N q where
  toFun x := ⟨fun n => finiteMap J f q n (x.val n),fun i j d =>
    (finiteMap_down J f q d _).trans (congrArg (finiteMap J f q i) (x.property i j d))⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (finiteMap J f q i) (x.val i) (y.val i))
  map_smul' z x := Subtype.ext (funext fun i => map_smul (finiteMap J f q i) z (x.val i))

theorem linear_283_natural (A : ANM) [CompactSpace A.center.space] {F G : Sh A.X}
    (hF : Coherent F) (hG : Coherent G) (f : F ⟶ G) (q : ℕ) (x : onFormal A.I F q) :
    linear_283 A hG q (formalMap A.I f q x) =
      compatibleMap A.I f q (linear_283 A hF q x) := by
  apply Subtype.ext
  funext i
  change (linear_283 A hG q (formalMap A.I f q x)).val i =
    finiteMap A.I f q i ((linear_283 A hF q x).val i)
  rw [linear_283_apply,linear_283_apply]
  have t := projections_natural A.complex A.coherent hF hG f i
  exact (Sheaf.H.map_comp_apply (inducedCompletion A.I f)
    ((Powers.analyticCone A.complex A.coherent hG).π.app (op i)) x).symm.trans
    ((congrArg (fun a => Sheaf.H.map a q x) t).trans (Sheaf.H.map_comp_apply _ _ x))

end JetCohomology
end ANNS.ChapterIV.SteinLimit
