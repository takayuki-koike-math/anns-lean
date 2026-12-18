module

public import Oka.NormalizeDenseSection

/-! Non-zero-divisors in a reduced complex space are exactly functions with locally dense nonzero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem germ_zero_iff (hp : p ∈ U) (s : Coeff A.R U) :
    germ A.R hp s = 0 ↔ ∀ᶠ y in 𝓝 p, sectionFn A U s y = 0 := by
  have e := (baseTest A).eq hp hp (s := s) (t := 0)
  rw [map_zero,nhdsWithin_univ] at e
  have z : (baseTest A).fn U 0 = 0 := by
    funext y
    change sectionFn A U 0 y = 0
    by_cases h : y ∈ U
    · rw [sectionFn_apply _ h,map_zero]
    exact dite_eq_right h
  rw [z] at e
  exact e

theorem nonzero_criterion (a : Atlas A) (hp : p ∈ U) (s : Coeff A.R U) :
    germ A.R hp s ∈ nonZeroDivisors (baseStalk A p) ↔
      ∀ᶠ x in 𝓝 p, x ∈ closure {y | sectionFn A U s y ≠ 0} := by
  refine ⟨section_dense a,fun d => mem_nonZeroDivisors_iff_left.mpr ?_⟩
  intro b e
  obtain ⟨V,i,hv,t,rfl⟩ := StalkRing.repr b hp
  rw [← StalkRing.restrict A.R i hv s,← map_mul,germ_zero_iff] at e
  rw [germ_zero_iff]
  filter_upwards [d,e.eventually_nhds,V.isOpen.mem_nhds hv] with x hx h hx'
  by_contra k
  apply mem_closure_iff_frequently.mp hx
  filter_upwards [h,V.isOpen.mem_nhds hx',(sectionFn_hol t hx').continuousAt.eventually_ne k]
    with y hy i' n l
  rw [sectionFn_apply _ i',map_mul,A.res] at hy
  exact l ((sectionFn_apply s (i i')).trans
    ((mul_eq_zero.mp hy).resolve_right fun z => n ((sectionFn_apply t i').trans z)))
end Oka.Grauert.Normalize
