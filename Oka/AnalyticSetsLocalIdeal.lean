module

public import Oka.AnalyticSetsIrreducible
public import Oka.NullRelations

/-! Local defining ideals of analytic subspaces. Membership equals vanishing on some relative neighbourhood, with no global Stein hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}

variable {J : Type} [Fintype J] (s : J → Sec (sheaf D E) U)
variable (k : Generates _ s)

include k
theorem near_ideal (hp : p ∈ U) (g : Coeff S U) :
    germ S hp g ∈ generated (fun j => (s j).val) hp ↔
      ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, y ∈ E → B.ev (⟨y,hy⟩ : U) (D.map U g) = 0 := by
  constructor
  · intro h
    obtain ⟨V,i,hv,a,e⟩ := (combination hp _ _).mp h
    filter_upwards [V.isOpen.mem_nhds hv] with y hy _ hE
    have z (j) : B.ev (⟨y,hy⟩ : V) (D.map V (ρ S i (s j).val)) = 0 := by
      rw [eval_res]
      exact eval D (s j) _ hE
    rw [← eval_res D i (⟨y,hy⟩ : V) g,e]
    simp only [map_sum,map_mul,z,mul_zero,Finset.sum_const_zero]
  intro h
  obtain ⟨L,t,u,hp'⟩ := mem_nhds_iff.mp h
  let V := U ⊓ (⟨L,u⟩ : Opens Y)
  have i : V ≤ U := inf_le_left
  have hv : p ∈ V := ⟨hp,hp'⟩
  have e : B.vanishes E (D.map V (ρ S i g)) := by
    intro y hy
    rw [eval_res]
    exact t y.property.2 _ hy
  obtain ⟨W,j,hw,a,w⟩ := k.expand i ⟨_,e⟩ p hv
  have h' := congrArg (fun z : Sec (sheaf D E) W => z.val) w
  rw [Submodule.coe_sum] at h'
  apply (combination hp _ _).mpr
  exact ⟨W,j.trans i,hw,a,(Transfer.rr j i g).symm.trans h'.symm⟩
end Oka.Grauert.AnalyticSets
