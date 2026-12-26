module

public import ANNSUedaBridge.JetComparisonModule

/-! # ANNS IV.2.28. Naturality and the analytic restriction in the category of complex vector spaces -/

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



def linearJetsMap (J : DefiningIdeal R) (f : M ⟶ N) (q : ℕ) :
    linearJets J M q ⟶ linearJets J N q where
  app i := ModuleCat.ofHom (finiteMap J f q i.unop)
  naturality i j d := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (finiteMap_down J f q (leOfHom d.unop) x).symm

variable (A : ANM) [CompactSpace A.center.space] {F G : Sh A.X}
    (hF : Coherent F) (hG : Coherent G) (f : F ⟶ G) (q : ℕ)

theorem module_283_natural :
    ModuleCat.ofHom (formalMap A.I f q) ≫ (module_283 A hG q).hom =
      (module_283 A hF q).hom ≫ limMap (linearJetsMap A.I f q) := by
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [Category.assoc,Category.assoc,module_283_proj,limMap_π,← Category.assoc,module_283_proj]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun z : compatible A.I G q => z.val n)
    (linear_283_natural A hF hG f q x)

theorem module_283_rho (n : ℕ) :
    ModuleCat.ofHom (rhoHatLinear A.I F q) ≫ (module_283 A hF q).hom ≫
      limit.π (linearJets A.I F q) (op n) = ModuleCat.ofHom (rhoLinear A.I F q n) := by
  rw [module_283_proj]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact linear_283_rho A hF q x n

end JetCohomology
end ANNS.ChapterIV.SteinLimit
