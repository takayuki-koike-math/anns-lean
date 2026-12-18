module

public import Oka.NullCombination

/-! Local analytic Nullstellensatz for an arbitrary analytic space with locally nilpotent thickening, expressed both by an equation on a neighbourhood and by the radical in the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)

variable (hp : p ∈ U) (f : J → Coeff S U) (g : Coeff S U)

def Near (p : Y) (f : J → Coeff S U) (g : Coeff S U) : Prop :=
  ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, (∀ j, B.ev ⟨y,hy⟩ (D.map U (f j)) = 0) →
    B.ev ⟨y,hy⟩ (D.map U g) = 0

omit [Fintype J] in
theorem restricted (i : V ≤ U) (h : p ∈ V) :
    generated (fun j => ρ S i (f j)) h = generated f (i h) := by
  simp only [generated,StalkRing.restrict]

include hp b
theorem local_iff :
    let _ := StalkRing.ring D p
    germ S hp g ∈ (generated f hp).radical ↔ Near D p f g := by
  let _ := StalkRing.ring D p
  constructor
  · intro he
    obtain ⟨n,_,V,i,hv,c,e⟩ := (power D hp f g).mp he
    filter_upwards [V.isOpen.mem_nhds hv] with y hy h k
    have t := congrArg ((B.ev (⟨y,hy⟩ : V)).comp (D.map V)) e
    simp only [RingHom.comp_apply,map_pow,map_sum,map_mul,D.map_res,B.res,k,mul_zero,
      Finset.sum_const_zero] at t
    exact eq_zero_of_pow_eq_zero t
  intro he
  obtain ⟨W,hW,oW,x⟩ := mem_nhds_iff.mp he
  let V : Opens Y := U ⊓ ⟨W,oW⟩
  have i : V ≤ U := inf_le_left
  have hv : p ∈ V := ⟨hp,x⟩
  have h : VanishesOn D (fun j => ρ S i (f j)) (ρ S i g) := by
    intro y hy
    simp only [D.map_res,B.res] at hy ⊢
    exact hW y.property.2 _ hy
  have hg := member D b hv _ _ h
  rw [StalkRing.restrict,restricted] at hg
  exact hg

theorem division :
    Near D p f g ↔
      ∃ (n : ℕ) (_ : 0 < n) (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ c : J → Coeff S V,
        (ρ S i g)^n = ∑ j, c j * ρ S i (f j) :=
  (local_iff D b hp f g).symm.trans (power D hp f g)
end Oka.Grauert.Nullstellensatz
