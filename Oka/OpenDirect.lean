module

public import Oka.OpenResolution
public import Oka.SteinIntersections

/-! Open base change for all higher direct images of modules over sheaves of rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (U : Opens Y) (M : SheafOfModules.{0} R)


def part (f : TopCat.of X ⟶ TopCat.of Y) (U : Opens Y) :
    TopCat.of (pre f U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,x.property⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem eq_pre (f : TopCat.of X ⟶ TopCat.of Y) (V : Opens U) :
    up (pre f U) (pre (part f U) V) = pre f (up U V) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨part f U a,ha,rfl⟩
  · rintro ⟨a,ha,e⟩
    let p : pre f U := ⟨x,show f x ∈ U from e ▸ a.property⟩
    exact ⟨p,show part f U p ∈ V from (show a = part f U p from Subtype.ext e) ▸ ha,rfl⟩

def partHom : ring U S ⟶ ((Opens.map (part f U)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology (pre f U))).obj
      (ring (pre f U) R) where
  hom := {
    app V := RingCat.ofHom ((ρ R (eq_pre U f V.unop).le).comp (pull σ (up U V.unop)))
    naturality := by
      intro V W i
      ext a
      change ρ R _ (pull σ _ (ρ S (up_mono U i.unop.le) a)) =
        ρ R (up_mono _ (pre_le (part f U) i.unop.le)) (ρ R _ (pull σ _ a))
      rw [← pull_res,Transfer.rr,Transfer.rr] }

abbrev left := restrict U (push σ M)
abbrev right := push (partHom σ U) (restrict (pre f U) M)

def forth : left σ U M ⟶ right σ U M where
  val := {
    app V := ModuleCat.ofHom (X := Sec (left σ U M) V.unop) (Y := Sec (right σ U M) V.unop)
      { toFun := rst M (eq_pre U f V.unop).le
        map_add' x y := Thickening.rst_add M _ _ _
        map_smul' a x := rst_smul M (eq_pre U f V.unop).le (pull σ _ a) x }
    naturality := by
      intro V W i
      ext x
      exact (rst_rst M (eq_pre U f W.unop).le (pre_le f (up_mono U i.unop.le)) x).trans
        (rst_rst M (up_mono _ (pre_le (part f U) i.unop.le)) (eq_pre U f V.unop).le x).symm }

def reverse : right σ U M ⟶ left σ U M where
  val := {
    app V := ModuleCat.ofHom (X := Sec (right σ U M) V.unop) (Y := Sec (left σ U M) V.unop)
      { toFun := rst M (eq_pre U f V.unop).ge
        map_add' x y := Thickening.rst_add M _ _ _
        map_smul' := by
          intro a x
          exact (rst_smul M (eq_pre U f V.unop).ge
            (ρ R (eq_pre U f V.unop).le (pull σ _ a)) x).trans (by rw [Transfer.rr,ρ_id]; rfl) }
    naturality := by
      intro V W i
      ext x
      exact (rst_rst M (eq_pre U f W.unop).ge (up_mono _ (pre_le (part f U) i.unop.le)) x).trans
        (rst_rst M (pre_le f (up_mono U i.unop.le)) (eq_pre U f V.unop).ge x).symm }

def commute : direct σ ⋙ resF U S ≅ resF (pre f U) R ⋙ direct (partHom σ U) :=
  NatIso.ofComponents (fun L => {
    hom := forth σ U L
    inv := reverse σ U L
    hom_inv_id := by
      ext V x
      exact (rst_rst L (eq_pre U f V.unop).ge (eq_pre U f V.unop).le x).trans (rst_id _ _)
    inv_hom_id := by
      ext V x
      exact (rst_rst L (eq_pre U f V.unop).le (eq_pre U f V.unop).ge x).trans (rst_id _ _) })
    (by
      intro P Q a
      ext V x
      exact (action_res a (eq_pre U f V.unop).le x).symm)

def open_base_change (q : ℕ) :
    restrict U (((direct σ).rightDerived q).obj M) ≅
      ((direct (partHom σ U)).rightDerived q).obj (restrict (pre f U) M) :=
  derived _ _ _ _ (commute σ U) M q

end Oka.Grauert.Locality
