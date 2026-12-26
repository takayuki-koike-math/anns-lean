module

public import ANNS.ChapterII.ProjectiveCechIso
public import ANNS.ChapterII.CechLerayComparison
public import ANNSUedaBridge.FormalIVTowerAcyclic
public import ANNSUedaBridge.FormalIVAnalyticAcyclic
public import ANNSUedaBridge.FormalModuleAnalyticLimit
public import ANNS.ChapterIII.CartanSerreFinite
public import ANNS.ChapterIII.CoherentOpenAcyclic
public import ANNSUedaBridge.FiniteModelProposition
public import Oka.FiniteComparisonCohomology

/-! # ANNS IV.2.28. The canonical comparison and the degree-zero case -/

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


/-- Cohomology of the underlying additive sheaf. The maps are the ones
used in II.3.66 and in the natural Čech comparison of II.3.79. -/
def groups (X : TopCat.{0}) (q : ℕ) : AbSheaf X ⥤ AddCommGrpCat.{0} where
  obj F := AddCommGrpCat.of (Hs F q)
  map f := AddCommGrpCat.ofHom (Sheaf.H.map f q)
  map_id _ := by ext x; exact Sheaf.H.map_id_apply x
  map_comp f g := by ext x; exact Sheaf.H.map_comp_apply f g x

variable (D : ℕᵒᵖ ⥤ AbSheaf X)

def fromCech (U : ι → Opens X) (hu : iSup U = ⊤) (q : ℕ) :
    Towers.classes U q ⟶ groups X q where
  app F := OrderedCech.Comparison.comparison F q hu
  naturality f g a := by
    ext z
    exact kappa_natural a hu z

theorem post_square {F G : AbSheaf X ⥤ AddCommGrpCat.{0}} (v : F ⟶ G) :
    limit.post D F ≫ limMap (Functor.whiskerLeft D v) =
      v.app (limit D) ≫ limit.post D G := by
  apply limit.hom_ext
  intro i
  rw [Category.assoc,Category.assoc,limMap_π,limit.post_π,← Category.assoc,limit.post_π]
  exact v.naturality _

theorem post_transfer {F G : AbSheaf X ⥤ AddCommGrpCat.{0}} (v : F ⟶ G)
    (a : IsIso (v.app (limit D))) (b : ∀ i, IsIso (v.app (D.obj i)))
    (h : IsIso (limit.post D F)) : IsIso (limit.post D G) := by
  have : ∀ i, IsIso ((Functor.whiskerLeft D v).app i) := b
  have : IsIso (Functor.whiskerLeft D v) := NatIso.isIso_of_isIso_app _
  have e : limit.post D G =
      inv (v.app (limit D)) ≫ limit.post D F ≫ limMap (Functor.whiskerLeft D v) := by
    rw [post_square,IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

abbrev sections (X : TopCat.{0}) : AbSheaf X ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op ⊤)

def degreeZero (X : TopCat.{0}) : groups X 0 ≅ sections X :=
  NatIso.ofComponents (fun F => sheafZero F) (by
    intro F G f
    ext x
    exact (Sheaf.H.equiv₀_naturality (isTerminalTop (α:=Opens X)) f x).symm)

theorem post_zero : IsIso (limit.post D (groups X 0)) := by
  apply post_transfer D (degreeZero X).inv (by infer_instance) (fun i => by infer_instance)
  infer_instance

end JetCohomology
end ANNS.ChapterIV.SteinLimit
