module

public import Oka.CoverOpenDifferential

/-! Restriction identifies each positive Čech term with its counterpart on the open subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (U : Opens Y) {Z Z' : Opens U}

variable (M Ω l n)

def openMap : Open.restrict U (Cech.sheaf u.σ M Ω l n) ⟶
    Cech.sheaf (openLift u U).σ (localSource (f := f) M U) (pieces (pre f U) Ω) l n where
  val := {
    app := fun V => ModuleCat.ofHom
      (X := Cech.object u.σ M Ω l n (Open.up U V.unop))
      (Y := Cech.object (openLift u U).σ (localSource (f := f) M U)
        (pieces (pre f U) Ω) l n V.unop)
      { toFun := narrowTo (eq_pre U f V.unop).le
        map_add' := narrow_add _
        map_smul' := fun z x =>
          narrow_mul (eq_pre U f V.unop).le (pull u.σ (Open.up U V.unop) z) x }
    naturality := by
      intro V W i
      ext x
      exact (narrow_natural (eq_pre U f V.unop).le (eq_pre U f W.unop).le
        (pre_le (Locality.part f U) i.unop.le) (pre_le f (up_mono U i.unop.le))
        (show Co M Ω (pre f (Open.up U V.unop)) l n from x)).symm }

theorem openMap_bijective (Z : Opens U) :
    Function.Bijective (action (openMap u M Ω l n U) Z) :=
  narrow_bijective (M := M) (Ω := Ω) (l := l) (n := n) (eq_pre U f Z)

instance openMap_iso : IsIso (openMap u M Ω l n U) := by
  have hm : Mono (openMap u M Ω l n U) := by
    constructor
    intro L a b e
    ext V s
    exact (openMap_bijective u M Ω l n U V.unop).1 (congrArg (fun k => action k V.unop s) e)
  have he : Epi (openMap u M Ω l n U) := by
    apply epi_of_lifts
    intro V s p hp
    obtain ⟨x,hx⟩ := (openMap_bijective u M Ω l n U V).2 s
    exact ⟨V,le_rfl,hp,x,hx.trans (rst_id _ _).symm⟩
  exact isIso_of_mono_of_epi _
end Oka.Grauert.Perfect
