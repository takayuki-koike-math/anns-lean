module

public import ANNS.ChapterIII.GrauertFlat
public import ANNS.ChapterIII.GrauertLevelFunctions

/-! # ANNS III.2.190. The dense complex lines really are integral immersions of the Levi distribution -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Hypersurface Defining LeviLeaf Plurisubharmonic.Chain Jet
variable {z : H 2} {x : T}

def vertical : ℂ →L[ℝ] H 2 :=
  ContinuousLinearMap.pi (fun i => if i = (1 : Fin 2) then ContinuousLinearMap.id ℝ ℂ else 0)

theorem vertical_zero (u : ℂ) : vertical u 0 = 0 := rfl

theorem vertical_one (u : ℂ) : vertical u 1 = u := rfl

theorem pair_diff (s w : ℂ) : fderiv ℝ (pair s) w = vertical := by
  have h : pair s = fun y => pair s 0 + vertical y := by
    ext y i
    fin_cases i <;> simp [vertical,pair]
  rw [h]
  exact (vertical.hasFDerivAt.const_add (pair s 0)).fderiv

theorem horizontal (θ : ℝ) (s w : ℂ) :
    HorizontalAt (hypersurface ((cover θ).liftChart (pair s w)) (level s.re)) (pair s) w := by
  refine ⟨(pair_holo s w).contDiffAt.restrict_scalars ℝ,?_,cut s.re,
    smooth_defines (level_equation θ (z:=pair s w) rfl),?_⟩
  · rw [pair_diff]
    intro u v h
    exact congrFun h 1
  intro v
  rw [cut_horizontal,pair_diff]
  constructor
  · intro h
    refine ⟨v 1,?_⟩
    ext i
    fin_cases i
    · exact h.symm
    · rfl
  rintro ⟨u,rfl⟩
  rfl

theorem leaf_continuous (θ : ℝ) (s : ℂ) : Continuous (leaf θ s) :=
  (cover θ).local_homeomorph.continuous.comp
    (continuous_iff_continuousAt.mpr fun w => (pair_holo s w).continuousAt)

theorem integral (θ : ℝ) (s : ℂ) :
    Integral ℂ (torusAtlas θ) (level s.re) (leaf θ s) 2 := by
  apply Integral.of_centered (dim θ) (leaf_continuous θ s)
  intro w
  let e := (dim θ).coord (leaf θ s w)
  let t := (cover θ).liftChart (pair s w)
  have hw : leaf θ s w ∈ e.source := (dim θ).mem _
  have j : e (leaf θ s w) ∈ (e.symm.trans t).source :=
    ⟨e.map_source hw,show e.symm (e (leaf θ s w)) ∈ t.source by
      rw [e.left_inv hw];exact source θ (pair s w)⟩
  change HorizontalAt (hypersurface e (level s.re)) (e ∘ leaf θ s) w
  apply HorizontalAt.change (admitted θ (pair s w)) ((dim θ).admitted (leaf θ s w))
    ((e.continuousAt hw).comp (leaf_continuous θ s).continuousAt) j
  apply (horizontal θ s w).congr
  have k : pair s w ∈ t.target := (cover θ).local_homeomorph.self_mem_localInverseAt_target
  filter_upwards [(leaf_continuous θ s).continuousAt.eventually (e.open_source.eventually_mem hw),
      (pair_holo s w).continuousAt.eventually (t.open_target.eventually_mem k)] with y h₁ h₂
  change pair s y = t (e.symm (e (leaf θ s y)))
  rw [e.left_inv h₁]
  have q := t.right_inv h₂
  rw [show ⇑t.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _] at q
  exact q.symm

theorem dense_leaf (i : Irrational θ) (c : ℝ) :
    ∀ x ∈ level c, DenseLeaf (torusAtlas θ) (level c) x := by
  intro x hx
  obtain ⟨z,rfl,rfl⟩ := lift_level θ hx
  have e : pair (z 0) (z 1) = z := by ext j;fin_cases j <;> rfl
  exact ⟨ℂ,inferInstance,inferInstance,ℂ,inferInstance,inferInstance,inferInstance,
    inferInstance,1,leaf θ (z 0),z 1,integral θ (z 0),congrArg (πθ θ) e,(dense i _).ge⟩

end ANNS.ChapterIII.GrauertTorus

