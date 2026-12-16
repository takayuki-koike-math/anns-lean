module

public import Oka.ModuleDimensionShift

/-! Scalar action on ordinary abelian sheaf cohomology by functoriality, compatible with the connecting morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}



def multSec (M : SheafOfModules.{0} R) (s : Coeff R ⊤) (U : Opens X) :
    Sec M U →+ Sec M U where
  toFun x := ρ R (le_top : U ≤ ⊤) s • x
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

/-- Scalar multiplication considered as an endomorphism of the underlying
abelian sheaf. Left multiplication suffices even for a noncommutative ring. -/
def mult (M : SheafOfModules.{0} R) (s : Coeff R ⊤) : under M ⟶ under M where
  hom := {
    app U := AddCommGrpCat.ofHom (X := (under M).obj.obj U) (Y := (under M).obj.obj U)
      (multSec M s U.unop)
    naturality := by
      intro V W i
      ext x
      change ρ R (le_top : W.unop ≤ ⊤) s • rst M i.unop.le x =
        rst M i.unop.le (ρ R (le_top : V.unop ≤ ⊤) s • (show Sec M V.unop from x))
      rw [rst_smul,Transfer.rr] }

variable (M) (s t : Coeff R ⊤)

theorem mult_one : mult M 1 = 𝟙 _ := by
  ext U x
  change ρ R (le_top : U.unop ≤ ⊤) 1 • (show Sec M U.unop from x) = _
  rw [map_one,one_smul]
  rfl

theorem mult_add : mult M (s + t) = mult M s + mult M t := by
  ext U x
  change ρ R (le_top : U.unop ≤ ⊤) (s + t) • (show Sec M U.unop from x) = _
  rw [map_add,add_smul]
  rfl

theorem mult_mul : mult M (s * t) = mult M t ≫ mult M s := by
  ext U x
  change ρ R (le_top : U.unop ≤ ⊤) (s * t) • (show Sec M U.unop from x) = _
  rw [map_mul,mul_smul]
  rfl

variable {M}

theorem mult_natural (f : M ⟶ N) :
    mult M s ≫ (SheafOfModules.toSheaf R).map f =
      (SheafOfModules.toSheaf R).map f ≫ mult N s := by
  ext U x
  exact map_smul (action f U.unop) (ρ R le_top s) (show Sec M U.unop from x)

/-- The global section ring acts on the actual Ext groups used by mathlib. -/
abbrev ringModule (M : SheafOfModules.{0} R) (q : ℕ) :
    Module (Coeff R ⊤) ((under M).H q) where
  smul a x := Sheaf.H.map (mult M a) q x
  one_smul x := by
    change Sheaf.H.map (mult M 1) q x = _
    rw [mult_one,Sheaf.H.map_id_apply]
  mul_smul a b x := by
    change Sheaf.H.map (mult M (a*b)) q x = _
    rw [mult_mul,Sheaf.H.map_comp_apply]
    rfl
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a b x := by
    change Sheaf.H.map (mult M (a+b)) q x = _
    rw [mult_add,Sheaf.H.map_add_apply]
    rfl
  zero_smul x := by
    have e := Sheaf.H.map_add_apply (mult M 0) (mult M 0) x
    rw [← mult_add,add_zero] at e
    exact (add_eq_left.mp e.symm)

/-- Restriction of scalars along the given structure map. -/
abbrev complexModule (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    Module ℂ ((under M).H q) :=
  let _ := ringModule M q
  Module.compHom _ c

theorem delta_smul {S : ShortComplex (SheafOfModules.{0} R)} (h : S.ShortExact)
    (q : ℕ) (x : (under S.X₃).H q) :
    Sheaf.H.δ (under_exact h) q (q+1) rfl (Sheaf.H.map (mult S.X₃ s) q x) =
      Sheaf.H.map (mult S.X₁ s) (q+1) (Sheaf.H.δ (under_exact h) q (q+1) rfl x) := by
  let T := S.map (SheafOfModules.toSheaf R)
  let f : T ⟶ T := ShortComplex.homMk (mult _ s) (mult _ s) (mult _ s)
    (mult_natural s S.f) (mult_natural s S.g)
  exact Sheaf.H.δ_naturality q (q+1) rfl (under_exact h) (under_exact h) f x

end Oka.Grauert.Serre
