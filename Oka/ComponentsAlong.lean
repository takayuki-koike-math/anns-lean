module

public import Oka.ComponentsStratification

/-! The radical ideal of germs vanishing along an arbitrary subset in some neighbourhood. This also kills the locally nilpotent structure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}

def along (E : Set Y) (p : Y) : Ideal (stalk S p) where
  carrier := {z | ∃ (U : Opens Y) (hp : p ∈ U) (s : Coeff S U),
    B.vanishes E (D.map U s) ∧ germ S hp s = z}
  zero_mem' := ⟨⊤,trivial,0,by intro x _; rw [map_zero,map_zero],map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨U,hp,s,hs,rfl⟩ ⟨V,hq,t,ht,rfl⟩
    have i : U ⊓ V ≤ U := inf_le_left
    have j : U ⊓ V ≤ V := inf_le_right
    refine ⟨U ⊓ V,⟨hp,hq⟩,ρ S i s + ρ S j t,?_,?_⟩
    · intro x hx
      rw [map_add,map_add,Nullstellensatz.eval_res,Nullstellensatz.eval_res,
        hs _ hx,ht _ hx,zero_add]
    rw [map_add,StalkRing.restrict,StalkRing.restrict]
  smul_mem' := by
    rintro z _ ⟨U,hp,s,hs,rfl⟩
    obtain ⟨V,i,hv,t,rfl⟩ := StalkRing.repr z hp
    refine ⟨V,hv,t * ρ S i s,?_,?_⟩
    · intro x hx
      rw [map_mul,map_mul,Nullstellensatz.eval_res,hs _ hx,mul_zero]
    rw [map_mul,StalkRing.restrict,smul_eq_mul]

theorem along_iff (hp : p ∈ U) (s : Coeff S U) :
    germ S hp s ∈ along D E p ↔
      ∀ᶠ y in 𝓝 p, ∀ h : y ∈ U, y ∈ E → B.ev (⟨y,h⟩ : U) (D.map U s) = 0 := by
  constructor
  · rintro ⟨V,hv,t,k,e⟩
    obtain ⟨W,w,i,j,u⟩ := StalkRing.common e
    filter_upwards [W.isOpen.mem_nhds w] with y hy _ he
    rw [← Nullstellensatz.eval_res D j (⟨y,hy⟩ : W),← u,Nullstellensatz.eval_res]
    exact k _ he
  intro h
  obtain ⟨L,t,o,q⟩ := mem_nhds_iff.mp h
  let V := U ⊓ (⟨L,o⟩ : Opens Y)
  have i : V ≤ U := inf_le_left
  refine ⟨V,⟨hp,q⟩,ρ S i s,?_,StalkRing.restrict S i _ s⟩
  intro y hy
  rw [Nullstellensatz.eval_res]
  exact t y.property.2 _ hy
end Oka.Grauert.Components
