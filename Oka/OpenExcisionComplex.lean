module

public import Oka.OpenExcisionSections
public import Oka.OpenDirect
public import Oka.CechDirectImage
public import Oka.CechHomology

/-! Restriction of the source induces a chain map from the pushed injective resolution to the pushforward of the restricted resolution. -/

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
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

def along :
    S ⟶ ((Opens.map (inclusion U ≫ f)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology U)).obj (Open.ring U R) where
  hom := {
    app V := RingCat.ofHom
      ((pull (inclusionHom U R) (pre f V.unop)).comp (pull σ V.unop))
    naturality := by
      intro V W i
      ext t
      change pull (inclusionHom U R) _ (pull σ _ (ρ S i.unop.le t)) =
        ρ (Open.ring U R) (pre_le (inclusion U) (pre_le f i.unop.le))
          (pull (inclusionHom U R) _ (pull σ _ t))
      rw [pull_res (inclusionHom U R) (pre_le f i.unop.le),pull_res σ i.unop.le] }

def cutMap (M : SheafOfModules.{0} R) :
    push σ M ⟶ push (along U σ) (Open.restrict U M) :=
  (direct σ).map (restrict U M)

theorem cut_apply (M : SheafOfModules.{0} R) (V : Opens Y) (x : Sec (push σ M) V) :
    action (cutMap U σ M) V x = rst M (Open.cut U (pre f V)) x := rfl

theorem cut_commute (a : M ⟶ L) :
    cutMap U σ M ≫ (direct (along U σ)).map ((resF U R).map a) =
      (direct σ).map a ≫ cutMap U σ L := by
  ext V x
  exact action_res a (Open.cut U (pre f V.unop)) x

def cutComplex (J : InjectiveResolution M) :
    Restriction (ofComplex (Cech.K σ J))
      (ofComplex (Cech.K (along U σ) (Locality.resolution U J))) where
  r n := cutMap U σ (J.cocomplex.X (n-1))
  comm n := cut_commute U σ (J.cocomplex.d (n-1) n)
end Oka.Grauert.OpenExcision
