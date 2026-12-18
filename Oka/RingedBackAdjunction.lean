module

public import Oka.RingedArrowSemilinear
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-! Extension of scalars on sheaves via the mathlib adjunction, with evaluation on stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

abbrev back : SheafOfModules.{0} S ⥤ SheafOfModules.{0} R :=
  SheafOfModules.pullback.{0} (F := Opens.map f) (R := R) (S := S) σ

def adjunction : back σ ⊣ direct σ :=
  SheafOfModules.pullbackPushforwardAdjunction.{0} (F := Opens.map f) (R := R) (S := S) σ

def unit (M : SheafOfModules.{0} S) : M ⟶ push σ ((back σ).obj M) :=
  (adjunction σ).unit.app M

def adjoint : (back σ).obj M ⟶ N := ((adjunction σ).homEquiv _ _).symm v

@[reassoc]
theorem triangle : unit σ M ≫ (direct σ).map (adjoint σ v) = v :=
  ((adjunction σ).homEquiv M N).apply_symm_apply v

theorem unique {a b : (back σ).obj M ⟶ N}
    (e : unit σ M ≫ (direct σ).map a = unit σ M ≫ (direct σ).map b) : a = b :=
  ((adjunction σ).homEquiv M N).injective e

@[reassoc]
theorem unit_natural (a : M ⟶ M') :
    unit σ M ≫ (direct σ).map ((back σ).map a) = a ≫ unit σ M' :=
  ((adjunction σ).unit.naturality a).symm

@[reassoc]
theorem adjoint_natural (a : M ⟶ M') (b : N ⟶ N') (w : M' ⟶ push σ N')
    (e : a ≫ w = v ≫ (direct σ).map b) :
    (back σ).map a ≫ adjoint σ w = adjoint σ v ≫ b := by
  apply unique σ
  rw [Functor.map_comp,Functor.map_comp,unit_natural_assoc,triangle,triangle_assoc,e]

theorem adjoint_apply (z : G c M (f x)) :
    morph d x (adjoint σ v) (stalkMap σ c d x (unit σ M) z) =
      stalkMap σ c d x v z := by
  obtain ⟨U,_,h,s,rfl⟩ := repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [on_germ,on_germ,morph_germ]
  exact congrArg (fun w => germ d N (show x ∈ pre f U from h)
    (upstairs σ N U (action w U s))) (triangle σ v)
end Oka.Grauert.Ringed
