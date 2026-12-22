module

public import ANNS.ChapterIII.EllipticVariationLattice

/-! # ANNS Exercise III.1. Upper half-plane parameters and a real trivialization -/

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

variable {u v : Pair} {t z : ℂ}

def base : Opens ℂ := ⟨{t | 0 < t.im},isOpen_lt continuous_const Complex.continuous_im⟩
def center : base := ⟨Complex.I,by change 0 < Complex.I.im; simp⟩
abbrev Total := base × Torus

def coeff (t z : ℂ) : Pair :=
  ![z.re - z.im/t.im*t.re,z.im/t.im]

theorem coeff_value (ht : 0 < t.im) (u : Pair) : coeff t (value t u) = u := by
  ext i
  fin_cases i <;> simp [coeff,value,ht.ne']

theorem value_coeff (ht : 0 < t.im) (z : ℂ) : value t (coeff t z) = z := by
  apply Complex.ext <;> simp [coeff,value,ht.ne']

theorem coeff_center (z : ℂ) : coeff Complex.I z = pair z := by
  simp [coeff,pair]

def asBase (t : ℂ) : base := if ht : t ∈ base then ⟨t,ht⟩ else center

theorem asBase_coe (t : base) : asBase t = t := by
  simp [asBase,t.property]

theorem asBase_continuous : ContinuousOn asBase base := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  exact continuousOn_id.congr (fun t ht => by change t ∈ base at ht; simp [asBase,ht])

def pack : OpenPartialHomeomorph (base × Pair) (H 2) where
  toFun x := ![(x.1:ℂ),value x.1 x.2]
  invFun z := (asBase (z 0),coeff (z 0) (z 1))
  source := univ
  target := {z | z 0 ∈ base}
  map_source' x _ := x.1.property
  map_target' _ _ := trivial
  left_inv' x _ := by
    change (asBase x.1,coeff x.1 (value x.1 x.2)) = x
    rw [asBase_coe,coeff_value x.1.property]
  right_inv' z hz := by
    have ht : z 0 ∈ base := hz
    have he : (asBase (z 0) : ℂ) = z 0 := by simp [asBase,ht]
    change ![(asBase (z 0) : ℂ),value (asBase (z 0)) (coeff (z 0) (z 1))] = z
    rw [he,value_coeff ht]
    ext i
    fin_cases i <;> rfl
  open_source := isOpen_univ
  open_target := base.isOpen.preimage (continuous_apply _)
  continuousOn_toFun := by
    rw [continuousOn_univ,continuous_pi_iff]
    intro i
    fin_cases i <;> simp [value] <;> fun_prop
  continuousOn_invFun := by
    apply ContinuousOn.prodMk
    · exact asBase_continuous.comp (continuous_apply 0).continuousOn (fun _ h => h)
    rw [continuousOn_pi]
    intro i
    have hn (w : H 2) (hw : w 0 ∈ base) : (w 0).im ≠ 0 :=
      (show 0 < (w 0).im from hw).ne'
    fin_cases i <;> simp [coeff] <;> fun_prop (disch:=exact hn)

end ANNS.ChapterIII.EllipticVariation
