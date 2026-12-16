module

public import Oka.OpenSupportEquality
public import Oka.OpenCoherenceCover

/-! Extension by direct image along an open embedding is a right inverse of restriction of module sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein Stein.Open
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (U : Opens X) (L : SheafOfModules.{0} (Open.ring U R))


def inclusion (U : Opens X) : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

def inclusionHom (U : Opens X) (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) :
    R ⟶ ((Opens.map (inclusion U)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology U)).obj (Open.ring U R) where
  hom := {
    app V := RingCat.ofHom (ρ R (Open.cut U V.unop))
    naturality := by
      intro V W i
      ext s
      exact (Transfer.rr (Open.cut U W.unop) i.unop.le s).trans
        (Transfer.rr (up_mono U (pre_le (inclusion U) i.unop.le)) (Open.cut U V.unop) s).symm }

abbrev pushOpen := push (inclusionHom U R) L
abbrev restrictedPush := Open.restrict U (pushOpen U L)

theorem pre_up (V : Opens U) : pre (inclusion U) (up U V) = V := by
  ext x
  exact up_mem U x

def toLocal : restrictedPush U L ⟶ L where
  val := {
    app V := ModuleCat.ofHom (X := Sec (restrictedPush U L) V.unop) (Y := Sec L V.unop)
      { toFun := rst L (pre_up U V.unop).ge
        map_add' _ _ := Thickening.rst_add L _ _ _
        map_smul' := by
          intro a s
          exact (rst_smul L (pre_up U V.unop).ge
            (ρ R (Open.cut U (up U V.unop)) a) s).trans
            (congrArg (fun r : Coeff (Open.ring U R) V.unop =>
              r • rst L (pre_up U V.unop).ge s)
              ((Transfer.rr (up_mono U (pre_up U V.unop).ge) (Open.cut U (up U V.unop)) a).trans
                (Transfer.ρ_id _))) }
    naturality := by
      intro V W i
      ext s
      exact (rst_rst L (pre_up U W.unop).ge (pre_le (inclusion U) (up_mono U i.unop.le)) s).trans
        (rst_rst L i.unop.le (pre_up U V.unop).ge s).symm }

def fromLocal : L ⟶ restrictedPush U L where
  val := {
    app V := ModuleCat.ofHom (X := Sec L V.unop) (Y := Sec (restrictedPush U L) V.unop)
      { toFun := rst L (pre_up U V.unop).le
        map_add' _ _ := Thickening.rst_add L _ _ _
        map_smul' a s := rst_smul L (pre_up U V.unop).le a s }
    naturality := by
      intro V W i
      ext s
      exact (rst_rst L (pre_up U W.unop).le i.unop.le s).trans
        (rst_rst L (pre_le (inclusion U) (up_mono U i.unop.le)) (pre_up U V.unop).le s).symm }

def extensionIso : Open.restrict U (pushOpen U L) ≅ L where
  hom := toLocal U L
  inv := fromLocal U L
  hom_inv_id := by
    ext V s
    exact (rst_rst L (pre_up U V.unop).le (pre_up U V.unop).ge s).trans (rst_id _ _)
  inv_hom_id := by
    ext V s
    exact (rst_rst L (pre_up U V.unop).ge (pre_up U V.unop).le s).trans (rst_id _ _)

end Oka.Grauert.Locality
