module

public import Oka.StalkModuleAction

/-! Module structure of the complex stalk over the local ring, with central complex scalars and naturality. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}


theorem two_scalars (z w : stalk S p) (x : G c M p) :
    ∃ (U : Opens Y) (h : p ∈ U) (a b : Coeff S U) (s : Sec M U),
      StalkRing.germ S h a = z ∧ StalkRing.germ S h b = w ∧ ComplexStalk.germ c M h s = x := by
  obtain ⟨V,hv,a,b,rfl,rfl⟩ := StalkRing.pair z w
  obtain ⟨U,i,h,s,rfl⟩ := ComplexStalk.repr x hv
  exact ⟨U,h,ρ S i a,ρ S i b,s,StalkRing.restrict S i h _,StalkRing.restrict S i h _,rfl⟩

theorem two_vectors (z : stalk S p) (x y : G c M p) :
    ∃ (U : Opens Y) (h : p ∈ U) (a : Coeff S U) (s t : Sec M U),
      StalkRing.germ S h a = z ∧ ComplexStalk.germ c M h s = x ∧ ComplexStalk.germ c M h t = y := by
  obtain ⟨V,hv,b,v,rfl,rfl⟩ := representatives z x
  obtain ⟨U,i,h,t,rfl⟩ := ComplexStalk.repr y hv
  exact ⟨U,h,ρ S i b,rst M i v,t,StalkRing.restrict S i h _,at_res c i h v,rfl⟩

variable (c) (M) (p)

abbrev structureAt : Module (stalk S p) (G c M p) where
  smul := act
  one_smul x := by
    change act (1 : stalk S p) x = x
    obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [← map_one (StalkRing.germ S h),act_germ,one_smul]
  mul_smul z w x := by
    change act (z*w) x = act z (act w x)
    obtain ⟨U,h,a,b,s,rfl,rfl,rfl⟩ := two_scalars z w x
    rw [← map_mul,act_germ,act_germ,act_germ,mul_smul]
  smul_zero z := by
    change act z (0 : G c M p) = 0
    obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
    rw [← at_zero c (M := M) h,act_germ,smul_zero]
  smul_add z x y := by
    change act z (x+y) = act z x + act z y
    obtain ⟨U,h,a,s,t,rfl,rfl,rfl⟩ := two_vectors z x y
    rw [← at_add,act_germ,act_germ,act_germ,smul_add,at_add]
  add_smul z w x := by
    change act (z+w) x = act z x + act w x
    obtain ⟨U,h,a,b,s,rfl,rfl,rfl⟩ := two_scalars z w x
    rw [← map_add,act_germ,act_germ,act_germ,add_smul,at_add]
  zero_smul x := by
    change act (0 : stalk S p) x = 0
    obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [← map_zero (StalkRing.germ S h),act_germ,zero_smul,at_zero]

abbrev constants : ℂ →+* stalk S p := (StalkRing.global S p).comp c

theorem constant_action (z : ℂ) (x : G c M p) : act (constants c p z) x = z • x := by
  obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  change act (StalkRing.germ S (show p ∈ (⊤ : Opens Y) from trivial) (c z)) _ = _
  rw [← StalkRing.restrict S le_top h (c z),act_germ,at_scale]

abbrev tower :
    let _ := Module.compHom (stalk S p) (constants c p)
    let _ := structureAt c M p
    IsScalarTower ℂ (stalk S p) (G c M p) := by
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  exact ⟨fun z a x => by
    change (constants c p z * a) • x = z • (a • x)
    rw [mul_smul]
    exact constant_action c M p z (a • x)⟩

variable {M}

theorem act_natural (a : M ⟶ N) (z : stalk S p) (x : G c M p) :
    morph c p a (act z x) = act z (morph c p a x) := by
  obtain ⟨U,h,r,s,rfl,rfl⟩ := representatives z x
  rw [act_germ,morph_germ,morph_germ,act_germ,map_smul]
end Oka.Grauert.StalkModule
