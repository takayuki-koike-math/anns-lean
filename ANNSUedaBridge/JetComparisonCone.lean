module

public import ANNSUedaBridge.JetComparisonMaps

/-! # ANNS IV.2.28. The complex vector space of compatible families satisfies the universal property -/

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



theorem truncation_comp (J : DefiningIdeal R) (M : Sh R) (q : ℕ)
    {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) (x : onJet J M q k) :
    truncation J M q (a.trans b) x = truncation J M q a (truncation J M q b x) := by
  have e := ConcreteCategory.congr_hom
    ((jets J M q).map_comp (homOfLE b).op (homOfLE a).op) x
  exact e

def linearJets (J : DefiningIdeal R) (M : Sh R) (q : ℕ) : ℕᵒᵖ ⥤ ModuleCat ℂ where
  obj i := ModuleCat.of ℂ (onJet J M q i.unop)
  map f := ModuleCat.ofHom (truncation J M q (leOfHom f.unop))
  map_id i := by
    ext x
    exact ConcreteCategory.congr_hom ((jets J M q).map_id i) x
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact truncation_comp J M q (leOfHom g.unop) (leOfHom f.unop) x

def readJet (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :
    compatible J M q →ₗ[ℂ] onJet J M q n :=
  (LinearMap.proj n).comp (compatible J M q).subtype

def compatibleCone (J : DefiningIdeal R) (M : Sh R) (q : ℕ) : Cone (linearJets J M q) where
  pt := ModuleCat.of ℂ (compatible J M q)
  π :=
    { app := fun i => ModuleCat.ofHom (readJet J M q i.unop)
      naturality := by
        intro i j d
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (x.property j.unop i.unop (leOfHom d.unop)).symm }

def compatibleLift (J : DefiningIdeal R) (M : Sh R) (q : ℕ) (s : Cone (linearJets J M q)) :
    s.pt →ₗ[ℂ] compatible J M q where
  toFun x := ⟨fun n => s.π.app (op n) x,fun _ _ d =>
    ConcreteCategory.congr_hom (s.w (homOfLE d).op) x⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (s.π.app (op i)).hom x y)
  map_smul' z x := Subtype.ext (funext fun i => map_smul (s.π.app (op i)).hom z x)

def compatibleIsLimit (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    IsLimit (compatibleCone J M q) where
  lift s := ModuleCat.ofHom (compatibleLift J M q s)
  fac s i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  uniq s g e := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun n => ConcreteCategory.congr_hom (e (op n)) x)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
