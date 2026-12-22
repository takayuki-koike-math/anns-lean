module

public import ANNSUeda.PullFlat

/-! # ANNS IV.8.13. Holomorphic ratios of two defining equations on their entire overlap. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ : Set X}
  {A : System C J Ω} {B : System C K Ψ}

namespace Cartier
variable (A : Cover C J Ω) (B : Cover C K Ψ) (i : J) (j : K)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem hol_div {V : Set X} {f g : X → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f V)
    (hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g V)
    (hn : ∀ x ∈ V, g x ≠ 0) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun x => f x / g x) V := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv₀ hn)

/-- Also valid off the divisor. In particular no value of a
quotient of two zero complex numbers is used on the divisor. -/
theorem local_ratio (x : X) (hx : x ∈ A.domain i ∩ B.domain j) :
    ∃ (V : Set X) (a : X → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ A.domain i ∩ B.domain j ∧
      ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ a V ∧
      (∀ y ∈ V,a y ≠ 0) ∧ ∀ y ∈ V,A.coord i y = a y * B.coord j y := by
  let U := A.domain i ∩ B.domain j
  have ho : IsOpen U := (A.isOpen i).inter (B.isOpen j)
  have hf := (A.holomorphic i).mono (show U ⊆ A.domain i from inter_subset_left)
  have hg := (B.holomorphic j).mono (show U ⊆ B.domain j from inter_subset_right)
  by_cases h : x ∈ C
  · apply Main.exists_local_unit_factor_of_pointIdeal_eq (A.coord i) (B.coord j)
      U ho hf hg x hx
    exact (A.generates i x ⟨h,hx.1⟩).trans (B.generates j x ⟨h,hx.2⟩).symm
  let V := U ∩ B.coord j ⁻¹' ({0} : Set ℂ)ᶜ
  have hv : IsOpen V :=
    hg.continuousOn.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  have hn : ∀ y ∈ V,B.coord j y ≠ 0 := fun _ hy => hy.2
  refine ⟨V,fun y => A.coord i y / B.coord j y,hv,
    ⟨hx,mt (B.zero_iff j x hx.2).mp h⟩,inter_subset_left,
    hol_div (hf.mono inter_subset_left) (hg.mono inter_subset_left) hn,?_,?_⟩
  · intro y hy
    exact div_ne_zero (fun e => hn y hy
      ((B.zero_iff _ _ hy.1.2).mpr ((A.zero_iff _ _ hy.1.1).mp e))) (hn y hy)
  · exact fun _ hy => (div_mul_cancel₀ _ (hn _ hy)).symm

theorem cancel (h : interior C = ∅) {V : Set X} (ho : IsOpen V) (hv : V ⊆ A.domain i)
    {f g : X → ℂ} (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (he : ∀ y ∈ V,f y * A.coord i y = g y * A.coord i y) : EqOn f g V :=
  Main.continuousOn_mul_cancel_off_empty_interior C V h ho f g (A.coord i) hf hg
    (fun _ hy hn e => hn ((A.zero_iff _ _ (hv hy)).mp e)) he

theorem global_ratio (h : interior C = ∅) :
    ∃ a : X → ℂ, ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ a (A.domain i ∩ B.domain j) ∧
      (∀ x ∈ A.domain i ∩ B.domain j,a x ≠ 0) ∧
      ∀ x ∈ A.domain i ∩ B.domain j,A.coord i x = a x * B.coord j x := by
  classical
  let V := A.domain i ∩ B.domain j
  choose U b ho hx hs hh hn he using local_ratio A B i j
  let a := fun y => if hy : y ∈ V then b y hy y else 0
  refine ⟨a,?_,?_,?_⟩
  · intro x hxx
    have hi : a =ᶠ[𝓝 x] b x hxx := by
      filter_upwards [(ho x hxx).mem_nhds (hx x hxx)] with y hy
      have hm := hs x hxx hy
      dsimp only [a]
      rw [dite_eq_left hm]
      apply cancel B j h ((ho y hm).inter (ho x hxx))
        (fun _ ht => (hs y hm ht.1).2)
        ((hh y hm).continuousOn.mono inter_subset_left)
        ((hh x hxx).continuousOn.mono inter_subset_right) _ ⟨hx y hm,hy⟩
      intro v hv
      exact (he y hm v hv.1).symm.trans (he x hxx v hv.2)
    exact (((hh x hxx).contMDiffAt ((ho x hxx).mem_nhds (hx x hxx))).congr_of_eventuallyEq hi).contMDiffWithinAt
  · intro x hy
    dsimp only [a]
    rw [dite_eq_left hy]
    exact hn x hy x (hx x hy)
  · intro x hy
    dsimp only [a]
    rw [dite_eq_left hy]
    exact he x hy x (hx x hy)

end Cartier

end
end ANNS.ChapterIV.SmoothCurve
