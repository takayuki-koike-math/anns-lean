module

public import Oka.AdicMultiples

/-! The action of the full ring of global sections on a complex stalk agrees with the existing complex scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Parameter ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l m : List (Coeff S ⊤)}


/-- Commutativity is part of the analytic thickening data. -/
abbrev ring : CommRing (Coeff S ⊤) :=
  { (inferInstance : Ring (Coeff S ⊤)) with mul_comm := fun x y => D.comm x y }

abbrev scalars (L : SheafOfModules.{0} S) : Module (Coeff S ⊤) (G c L p) where
  smul z x := scale D c L p z x
  one_smul x := by
    change scale D c L p 1 x = x
    rw [scale,Parameter.times_one,ComplexStalk.id]
  mul_smul z w x := by
    change scale D c L p (z*w) x = scale D c L p z (scale D c L p w x)
    rw [D.comm z w,scale_mul]
  smul_zero z := map_zero (scale D c L p z)
  smul_add z x y := map_add (scale D c L p z) x y
  add_smul z w x := by
    change scale D c L p (z+w) x = scale D c L p z x + scale D c L p w x
    obtain ⟨V,_,hv,y,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [scale_germ,scale_germ,scale_germ,map_add,add_smul,at_add]
  zero_smul x := by
    change scale D c L p 0 x = 0
    obtain ⟨V,_,hv,y,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [scale_germ,map_zero,zero_smul,at_zero]

theorem constant_scale (z : ℂ) (x : G c L p) : scale D c L p (c z) x = z • x := by
  obtain ⟨V,_,hv,y,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [scale_germ,at_scale]

abbrev scalarTower (L : SheafOfModules.{0} S) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p L
    IsScalarTower ℂ (Coeff S ⊤) (G c L p) := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p L
  exact ⟨fun z s x => by
    change (c z * s) • x = z • (s • x)
    rw [mul_smul]
    exact constant_scale D c p z (s • x)⟩

end Oka.Grauert.Adic
