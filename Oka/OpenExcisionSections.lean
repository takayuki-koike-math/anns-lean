module

public import Oka.PointSupportSections
public import Oka.OpenModuleExtension

/-! Restriction to an open containing the support followed by direct image recovers the original sheaf, with no finiteness hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OpenExcision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (U : Opens X)

def restrict (M : SheafOfModules.{0} R) : M ⟶ pushOpen U (Open.restrict U M) where
  val := {
    app V := ModuleCat.ofHom (X := Sec M V.unop)
      (Y := Sec (pushOpen U (Open.restrict U M)) V.unop)
      { toFun := rst M (Open.cut U V.unop)
        map_add' _ _ := Thickening.rst_add M _ _ _
        map_smul' a s := rst_smul M (Open.cut U V.unop) a s }
    naturality := by
      intro V W i
      ext x
      exact (rst_rst M (Open.cut U W.unop) i.unop.le x).trans
        (rst_rst M (up_mono U (pre_le (inclusion U) i.unop.le))
          (Open.cut U V.unop) x).symm }

theorem carries (h : moduleSupport M ⊆ U) (V : Opens X) :
    Carries M V (up U (down U V)) :=
  fun x hx hs => ⟨⟨x,h hs⟩,hx,rfl⟩

theorem restrict_iso (h : moduleSupport M ⊆ U) : IsIso (restrict U M) := by
  have a : Mono (restrict U M) := by
    constructor
    intro B i j e
    ext V s
    apply (carries U h V.unop).sec_injective (Open.cut _ _)
    exact congrArg (fun t => action t V.unop s) e
  have b : Epi (restrict U M) := by
    apply epi_of_lifts
    intro V s p hp
    obtain ⟨t,rfl⟩ := (carries U h V).sec_onto (Open.cut _ _) s
    exact ⟨V,le_rfl,hp,t,(rst_id _ _).symm⟩
  exact isIso_of_mono_of_epi _

def recover (h : moduleSupport M ⊆ U) :
    M ≅ pushOpen U (Open.restrict U M) :=
  let _ := restrict_iso U h
  asIso (restrict U M)

def overTop (e : Open.restrict ⊤ M ≅ Open.restrict ⊤ L) : M ≅ L :=
  recover ⊤ (M := M) (Set.subset_univ _) ≪≫ (direct (inclusionHom ⊤ R)).mapIso e ≪≫
    (recover ⊤ (M := L) (Set.subset_univ _)).symm
end Oka.Grauert.OpenExcision
