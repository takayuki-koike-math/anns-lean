module

public import Oka.StalkModuleStructure
public import Oka.LocalGeneration

/-! Local generators give a finite module at the stalk, and local action recovers global multiplication. -/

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
variable (c) (M) (p)


theorem generated (hM : M.IsFiniteType) :
    let _ := structureAt c M p
    ∃ (I : Type) (_ : Fintype I) (v : I → G c M p),
      Submodule.span (stalk S p) (range v) = ⊤ := by
  let _ := structureAt c M p
  obtain ⟨U,hu,I,fI,s,hs⟩ := SiteSections.getSections _ hM p
  refine ⟨I,fI,fun i => ComplexStalk.germ c M hu (s i),eq_top_iff.mpr ?_⟩
  intro x _
  obtain ⟨V,i,hv,t,rfl⟩ := ComplexStalk.repr x hu
  obtain ⟨W,j,k,hw,b,hb⟩ := hs V i t p hv
  change (∑ l, b l • rst M k (s l)) = rst M j t at hb
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun l => StalkRing.germ S hw (b l),?_⟩
  have e := congrArg (ComplexStalk.germ c M hw) hb
  rw [at_sum,at_res] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro l _
  rw [← at_res c k hw]
  exact act_germ c M hw (b l) _

theorem finite (hM : M.IsFiniteType) :
    let _ := structureAt c M p
    Module.Finite (stalk S p) (G c M p) := by
  let _ := structureAt c M p
  obtain ⟨I,fI,v,hv⟩ := generated c M p hM
  refine ⟨?_⟩
  rw [← hv]
  exact Submodule.fg_span (finite_range v)

theorem global_act (D : Thickening S B) (z : Coeff S ⊤) (x : G c M p) :
    act (StalkRing.global S p z) x = scale D c M p z x := by
  obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [StalkRing.global,← StalkRing.restrict S le_top h z,act_germ,scale_germ]
end Oka.Grauert.StalkModule
