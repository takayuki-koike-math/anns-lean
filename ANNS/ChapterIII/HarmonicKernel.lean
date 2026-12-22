module

public import ANNS.ChapterIII.HarmonicArrows

/-! # ANNS III.2.78. The kernel on every open set and local lifting on arbitrary complex manifolds. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

open GermCondition

theorem ι_injective {s t : U → ℂ} (he : ι ∘ s = ι ∘ t) : s = t :=
  funext (fun y ↦ congrArg Prod.fst (congrFun he y))

theorem pair_kernel {s : U → ℂ × ℂ} (hs : (pairs A).isSection s) (he : q ∘ s = 0) :
    ∃ t : U → ℂ, IsLocallyConstant t ∧ ι ∘ t = s := by
  let f := Prod.fst ∘ extZero s
  let g := Prod.snd ∘ extZero s
  have he' (y : U) : (s y).2 = -(s y).1 :=
    (eq_neg_of_add_eq_zero_right (show (s y).1 + (s y).2 = 0 from congrFun he y))
  have hg : ∀ y ∈ U, A.AntiholomorphicAt f y := by
    intro y hy
    apply (anti A).congr (f := -g)
    · simpa only [neg_one_smul] using (anti A).smul (-1) (show (anti A).holds g y from (hs y hy).2)
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    change -(extZero s z).2 = (extZero s z).1
    rw [show extZero s z = s ⟨z,hz⟩ from extZero_eq s ⟨z,hz⟩,he',neg_neg]
  refine ⟨Prod.fst ∘ s,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,?_⟩
  · intro y
    have hh := (show A.Good f y from (hs y y.property).1).constant_near (hg y y.property)
    filter_upwards [(continuous_subtypeVal.continuousAt (x := y)).eventually hh] with z hz
    change (s z).1 = (s y).1
    rw [← extZero_eq s z,← extZero_eq s y]
    exact hz
  funext y
  exact Prod.ext rfl (he' y).symm

theorem q_local {s : U → ℂ} (hs : (pluriharmonic A).isSection s) (hx : x ∈ U) :
    ∃ (V : Opens X) (e : V ≤ U) (t : V → ℂ × ℂ), (pairs A).isSection t ∧
      q ∘ t = s ∘ (homOfLE e) ∧ x ∈ V := by
  have h : A.PluriharmonicOn (extZero s) U := hs
  obtain ⟨W,hw,ho,_,hu,g,k,hg,hk,he⟩ := h.split_near U.isOpen hx
  let V : Opens X := ⟨W,ho⟩
  let t := fun y ↦ (g y,k y)
  refine ⟨V,hu,fun z ↦ t z,((pairs A).section_iff (g := t) (fun _ ↦ rfl)).mpr
    (fun y hy ↦ ⟨hg y hy,hk y hy⟩),?_,hw⟩
  funext y
  exact (he y.property).symm.trans (extZero_eq s ⟨y,hu y.property⟩)

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
