module

public import Oka.SupportEquations
public import Oka.ParameterUnits
public import Oka.StalkParameter
public import Mathlib.RingTheory.Finiteness.Nakayama

/-! Local Nakayama for finite families on analytic thickenings, via the determinant trick on sections. -/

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


theorem inverse_local (b : Atlas B) (hp : p ∈ U) (r : Coeff S U)
    (h : B.ev ⟨p,hp⟩ (D.map U r) ≠ 0) :
    ∃ (W : Opens Y) (j : W ≤ U), p ∈ W ∧ ∃ d, d * ρ S j r = 1 := by
  obtain ⟨V,i,hv,t,ht⟩ := b.local_unit hp (D.map U r) h
  obtain ⟨W,j,hw,w,hw'⟩ := D.onto t p hv
  obtain ⟨L,hl,n,hn⟩ := D.nil p
  let k : W ⊓ L ≤ W := inf_le_left
  have he : D.map W (w * ρ S (j.trans i) r) = 1 := by
    change D.map W w = _ at hw'
    rw [map_mul,hw',← Transfer.rr j i r,D.map_res,D.map_res,← map_mul,ht,map_one]
  have hx := D.kills_res hn (inf_le_right (a := W))
  rw [map_one] at hx
  refine ⟨W ⊓ L,k.trans (j.trans i),⟨hw,hl⟩,correct D hx (t := ρ S k w) ?_⟩
  rw [← Transfer.rr k (j.trans i) r,← map_mul,D.map_res,he,map_one]

theorem annihilate_span [Fintype I] {g : I → Sec M U} (b : Atlas B)
    (hp : p ∈ V) (hz : value D z p = 0) (i : V ≤ U)
    (h : ∀ j, ∃ x ∈ spanAt M g i, ρ S (le_top (a := V)) z • x = rst M i (g j)) :
    ∃ (W : Opens Y) (k : W ≤ U), p ∈ W ∧ ∀ j, rst M k (g j) = 0 := by
  let _ : CommRing (Coeff S V) :=
    { (inferInstance : Ring (Coeff S V)) with mul_comm := fun x y => D.comm x y }
  let J := Ideal.span {ρ S (le_top (a := V)) z}
  have hm : ρ S (le_top (a := V)) z ∈ J := Ideal.subset_span (mem_singleton _)
  have hs : spanAt M g i ≤ J • spanAt M g i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨x,hx,he⟩ := h j
    change rst M i (g j) ∈ J • spanAt M g i
    rw [← he]
    exact Submodule.smul_mem_smul hm hx
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    J (spanAt M g i) (Submodule.fg_span (finite_range _)) hs
  have he : B.ev ⟨p,hp⟩ (D.map V r) ≠ 0 := by
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hr
    have e := congrArg (fun x => B.ev ⟨p,hp⟩ (D.map V x)) hw
    simp only [map_sub,map_one,map_mul,D.map_res,B.res] at e
    change B.ev ⟨p,trivial⟩ (D.map ⊤ z) = 0 at hz
    rw [hz,zero_mul,sub_eq_zero] at e
    rw [e]
    exact one_ne_zero
  obtain ⟨W,k,hw,d,hd⟩ := inverse_local D b hp r he
  refine ⟨W,k.trans i,hw,fun j => ?_⟩
  have hj := hr' _ (Submodule.subset_span (mem_range_self j))
  have hzero := congrArg (rst M k) hj
  rw [rst_smul,rst_rst,rst_zero] at hzero
  exact (one_smul (Coeff S W) _).symm.trans (by rw [← hd,mul_smul,hzero,smul_zero])

end Oka.Grauert.ComplexStalk
