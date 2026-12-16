module

public import Oka.SupportStalk
public import Oka.SectionGerms

/-! Pointwise local units and equations for the nonzero germ locus of a coherent section. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {E F : Set X} {p : X} {U V W : Opens X} {I : Type}



theorem Atlas.local_unit (a : Atlas A) (hp : p ∈ U) (c : Coeff A.R U)
    (h : A.ev ⟨p,hp⟩ c ≠ 0) :
    ∃ (W : Opens X) (k : W ≤ U), p ∈ W ∧ ∃ d, d * ρ A.R k c = 1 := by
  obtain ⟨V,i,hv,hs⟩ := a p U hp
  let k := (Open.up_le V (Y := ⊤)).trans i
  let q : V := ⟨p,hv⟩
  have hn : (onOpen A V).ev (⟨q,trivial⟩ : (⊤ : Opens V)) (ρ A.R k c) ≠ 0 :=
    fun hn => h ((A.res k ⟨p,(Open.up_mem V q).mpr trivial⟩ c).symm.trans hn)
  obtain ⟨T,l,ht,d,hd⟩ := local_inverse hs trivial _ hn
  refine ⟨Open.up V T,(Open.up_mono V l).trans k,(Open.up_mem V q).mpr ht,d,?_⟩
  rw [← Transfer.rr]
  exact hd

namespace AtPoint

theorem germ_equations (a : Atlas A) (h : Coherent A.R M) (s : Sec M U)
    (hp : p ∈ U) : EquationsAt A (germSupport M s) p := by
  obtain ⟨V,i,hv,J,fj,g,hg,he⟩ := solved M U h (fun _ : Unit => s) p hp
  refine ⟨V,hv,J,fj,fun j => g j (),?_⟩
  intro x
  constructor
  · rintro ⟨hx,hx'⟩ j
    by_contra hn
    obtain ⟨W,k,hw,d,hd⟩ := a.local_unit x.property _ hn
    have hr : g j () • rst M i s = 0 := by
      simpa only [Equation,Fintype.sum_unique] using hg j
    have hzero : rst M (k.trans i) s = 0 := by
      have e := congrArg (rst M k) hr
      rw [rst_smul,rst_rst,rst_zero] at e
      rw [← one_smul (Coeff A.R W) (rst M (k.trans i) s),← hd,mul_smul,e,smul_zero]
    apply hx'
    exact (at_res (k.trans i) hw s).symm.trans (by rw [hzero,at_zero])
  intro h0
  refine ⟨i x.property,fun hz => ?_⟩
  obtain ⟨L,hl,l,hs⟩ := vanishes hz
  let T := L ⊓ V
  let j : T ≤ V := inf_le_right
  have hr : Equation M (fun _ : Unit => s) (j.trans i) (fun _ => 1) := by
    simp only [Equation,Fintype.sum_unique,one_smul]
    exact (rst_rst M inf_le_left l s).symm.trans (by rw [hs,rst_zero])
  obtain ⟨D,k,hd,b,hb⟩ := he T j _ hr x.val ⟨hl,x.property⟩
  have e := congrArg (A.ev (⟨x.val,hd⟩ : D)) (hb ())
  rw [map_sum,A.res,map_one] at e
  apply zero_ne_one (α := ℂ)
  rw [← e]
  symm
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul,A.res,h0 j,mul_zero]

end AtPoint

theorem support_analytic (a : Atlas A) (h : Coherent A.R M) :
    AnalyticSubset A (moduleSupport M) := by
  apply analytic_iff_equations.mpr
  intro x
  obtain ⟨U,hx,I,fi,g,hg⟩ := Thickening.generating h.1 x
  apply (EquationsAt.finite_union (fun i => AtPoint.germ_equations a h (g i) hx)).congr
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact (AtPoint.support_generated hg hy).symm

end Oka.Grauert
