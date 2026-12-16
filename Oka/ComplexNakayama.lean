module

public import Oka.LocalNakayama
public import Oka.StalkVanish

/-! The complex stalk modulo a single parameter detects support of any finite type module at a zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ComplexStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening Transfer AnalyticSheaf Parameter
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I : Type}
variable {B : Functions Y} (D : Thickening S B)
variable {M : SheafOfModules.{0} S} {z : Coeff S ⊤}
variable (c : ℂ →+* Coeff S ⊤)


theorem span_lift {g : I → Sec M U} (hg : Generates M g) (hp : p ∈ U)
    (h : Function.Surjective (scale D c M p z)) (s : Sec M U) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧
      ∃ x ∈ spanAt M g i, ρ S (le_top (a := V)) z • x = rst M i s := by
  obtain ⟨x,hx⟩ := h (germ c M hp s)
  obtain ⟨V,i,hv,t,rfl⟩ := repr x hp
  rw [scale_germ] at hx
  obtain ⟨W,hw,j,k,e⟩ := common hx
  obtain ⟨L,l,hl,ht⟩ := hg (j.trans i) (rst M j t) p hw
  refine ⟨L,l.trans k,hl,_,ht,?_⟩
  rw [rst_smul,Transfer.rr] at e
  rw [← rst_rst _ l k,e.symm,rst_smul,Transfer.rr]

theorem nakayama (b : Atlas B) (ht : M.IsFiniteType) (hz : value D z p = 0)
    (h : Function.Surjective (scale D c M p z)) : p ∉ moduleSupport M := by
  obtain ⟨U,hp,I,fi,g,hg⟩ := generating ht p
  choose V i hv x hx ex using fun j => span_lift D c hg hp h (g j)
  obtain ⟨W,k,hw,l⟩ := refine_all hp hv
  have hm (j : I) : ∃ y ∈ spanAt M g k, ρ S (le_top (a := W)) z • y = rst M k (g j) := by
    refine ⟨_,span_cut (hx j) (l j),?_⟩
    have h' := congrArg (rst M (l j)) (ex j)
    rw [rst_smul,Transfer.rr,rst_rst] at h'
    exact h'
  obtain ⟨L,m,hl,he⟩ := annihilate_span D b hw hz k hm
  intro hs
  apply hs
  refine ⟨L,hl,?_⟩
  intro V j s
  choose W l hw a ha using fun y : V => hg.expand (j.trans m) s y y.property
  apply local_eq _ l (fun y hy => ⟨⟨y,hy⟩,hw _⟩)
  intro y
  rw [rst_zero,← ha]
  apply Finset.sum_eq_zero
  intro r _
  rw [← rst_rst M ((l y).trans j) m,he,rst_zero,smul_zero]

theorem germ_zero (h : p ∉ moduleSupport M) (x : G c M p) : x = 0 := by
  obtain ⟨U,hp,he⟩ := not_not.mp h
  obtain ⟨W,i,hw,s,rfl⟩ := repr x hp
  rw [he i s,at_zero]

theorem residue_zero_iff (b : Atlas B) (ht : M.IsFiniteType) (hz : value D z p = 0) :
    Subsingleton (Reduction D c M p z) ↔ p ∉ moduleSupport M := by
  constructor
  · intro h
    apply nakayama D c b ht hz
    intro x
    exact (Submodule.Quotient.mk_eq_zero (x := x) (scale D c M p z).range).mp (h.elim _ _)
  · intro h
    apply _root_.subsingleton_of_forall_eq 0
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [germ_zero c h x]
    exact Submodule.Quotient.mk_zero _

end Oka.Grauert.ComplexStalk
