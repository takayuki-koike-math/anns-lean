module

public import Oka.DerivedScalar
public import Oka.ThickMap

/-! Multiplication on modules over a thickening, and its compatibility with the actual right derived pushforward. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}


def times (T : Thickening R A) (M : SheafOfModules.{0} R) (z : Coeff R ⊤) : M ⟶ M where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := M.val.obj U)
      { toFun x := ρ R (le_top (a := U.unop)) z • x
        map_add' _ _ := smul_add _ _ _
        map_smul' a x := by
          change ρ R (le_top (a := U.unop)) z • (a • x) = a • (ρ R (le_top (a := U.unop)) z • x)
          rw [← mul_smul,← mul_smul,T.comm _ a] }
    naturality := by
      intro V W i
      ext x
      change ρ R (le_top (a := W.unop)) z • rst M i.unop.le x =
        rst M i.unop.le (ρ R (le_top (a := V.unop)) z • x)
      rw [rst_smul,Transfer.rr] }

theorem natural (T : Thickening R A) (z : Coeff R ⊤) (a : M ⟶ N) :
    times T M z ≫ a = a ≫ times T N z := by
  ext U x
  exact map_smul (action a U.unop) (ρ R le_top z) x

variable (M) (z : Coeff S ⊤)

abbrev image (q : ℕ) := ((direct u.σ).rightDerived q).obj M

theorem push_times :
    (direct u.σ).map (times T M (pull u.σ ⊤ z)) = times D (push u.σ M) z := by
  ext V x
  change ρ R (pre_le f (le_top (a := V.unop))) (pull u.σ ⊤ z) •
    upstairs u.σ M V.unop x = pull u.σ V.unop (ρ S le_top z) • upstairs u.σ M V.unop x
  rw [pull_res]

theorem derived_times (q : ℕ) :
    ((direct u.σ).rightDerived q).map (times T M (pull u.σ ⊤ z)) =
      times D (image u M q) z :=
  scalar_derived (direct u.σ) (fun K => times T K (pull u.σ ⊤ z)) (natural T (pull u.σ ⊤ z))
    (fun L => times D L z) (natural D z) (fun K => push_times u K z) M q

end Oka.Grauert.Parameter
