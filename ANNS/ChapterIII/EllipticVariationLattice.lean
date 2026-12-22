module

public import ANNS.ChapterIII.GrauertTorus
public import ANNS.ChapterIII.CurveDiskExclusion

/-! # ANNS Exercise III.1. The fixed real torus and its lattice covering -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

abbrev Pair := Fin 2 → ℝ
abbrev Torus := Fin 2 → AddCircle (1:ℝ)

def cover : AdditiveCovering Pair Torus where
  projection := {
    toFun u i := (u i : AddCircle (1:ℝ))
    map_zero' := by ext; simp
    map_add' u v := by ext; simp }
  local_homeomorph := (AlgebraicTopology.isCoveringMap_pi
    (fun _ : Fin 2 => ((↑) : ℝ → AddCircle (1:ℝ)))
    (fun _ => AddCircle.isCoveringMap_coe (1:ℝ))).isLocalHomeomorph
  surjective := by
    intro u
    choose t ht using fun i => QuotientAddGroup.mk_surjective (u i)
    exact ⟨t,funext ht⟩

abbrev π := cover.projection

def pair (z : ℂ) : Pair := ![z.re,z.im]

def value (t : ℂ) (u : Pair) : ℂ := (u 0 : ℂ) + u 1 * t

theorem pair_value (u : Pair) : pair (value Complex.I u) = u := by
  ext i
  fin_cases i <;> simp [pair,value]

theorem value_pair (z : ℂ) : value Complex.I (pair z) = z := by
  simp [value,pair]

theorem pair_add (z w : ℂ) : pair (z+w) = pair z + pair w := by
  ext i
  fin_cases i <;> simp [pair]

theorem value_add (t : ℂ) (u v : Pair) :
    value t (u+v) = value t u + value t v := by
  simp only [value,Pi.add_apply,Complex.ofReal_add]
  ring

theorem integer_period (m n : ℤ) : π ![(m:ℝ),(n:ℝ)] = 0 := by
  ext i
  change ((![ (m:ℝ), (n:ℝ)] i) : AddCircle (1:ℝ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  fin_cases i
  · exact ⟨m,by simp⟩
  exact ⟨n,by simp⟩

theorem periodic_bounded {g : ℂ → ℂ} (hg : Continuous g)
    (h : ∀ z : ℂ,∀ k : Pair,π k = 0 → g (z + value Complex.I k) = g z) :
    Bornology.IsBounded (range g) := by
  let v (p : Torus) := g (value Complex.I (cover.representative p))
  have he (u : Pair) : v (π u) = g (value Complex.I u) := by
    let k := cover.representative (π u) - u
    have hk : π k = 0 := by unfold k; rw [map_sub,cover.projection_representative,sub_self]
    rw [← h _ k hk,← value_add,show u+k = cover.representative (π u) by unfold k; abel]
  have hc : Continuous v := by
    rw [(cover.local_homeomorph.isOpenMap.isQuotientMap cover.local_homeomorph.continuous
      cover.surjective).continuous_iff]
    rw [show v ∘ π = g ∘ value Complex.I from funext he]
    exact hg.comp (by unfold value; fun_prop)
  apply (isCompact_range hc).isBounded.subset
  rintro _ ⟨z,rfl⟩
  exact ⟨π (pair z),(he _).trans (congrArg g (value_pair z))⟩

end ANNS.ChapterIII.EllipticVariation
