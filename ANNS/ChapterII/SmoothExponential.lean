module

public import ANNS.ChapterII.SmoothExponentialUnits

/-! # ANNS II.3.87. The normalized exponential admits local smooth logarithms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace SmoothExponentialSequence
open scoped ContDiff Manifold
open OrderedCech OrderedCech.Comparison ANNS.LineClass Transition OrderedCech.TopologicalComparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

def sequence : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (incl E X) (exponential E X) (by
    ext U x
    apply Subtype.ext
    funext p
    exact congrArg Additive.ofMul (exp_int (x.val p)))

theorem exp_epi : Epi (exponential E X) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U y x hx
  let a := val (y.val ⟨x,hx⟩)
  have ha : a ≠ 0 := (y.val ⟨x,hx⟩).toMul.ne_zero
  let W := {p : U | val (y.val p) / a ∈ Complex.slitPlane}
  have hW : IsOpen W :=
    Complex.isOpen_slitPlane.preimage ((ContMDiff.continuous y.property).div_const a)
  have hw : (⟨x,hx⟩ : U) ∈ W := by
    change a / a ∈ Complex.slitPlane
    rw [div_self ha]
    exact Complex.one_mem_slitPlane
  let V : Opens X := ⟨Subtype.val '' W,U.isOpen.isOpenMap_subtypeVal _ hW⟩
  have j : V ≤ U := by rintro _ ⟨p,_,rfl⟩; exact p.property
  let i := homOfLE j
  have hi (p : V) : i p ∈ W := by
    obtain ⟨q,hq,e⟩ := p.property
    rwa [show i p = q from Subtype.ext e.symm]

  let g : V → ℂ := fun p ↦ val (y.val (i p))
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g :=
    (smoothValues E X).res i (val ∘ y.val) y.property
  have hlog : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (AnnularExponential.logAt a ∘ g) := by
    intro p
    have hl : ContDiffAt ℝ ∞ Complex.log (g p / a) :=
      (Complex.contDiffAt_log (hi p)).restrict_scalars ℝ
    have hd : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z/a) (g p) := contDiffAt_id.div_const a
    have h : ContDiffAt ℝ ∞ (AnnularExponential.logAt a) (g p) :=
      ((ContDiffAt.comp (f := fun z : ℂ ↦ z/a) _ hl hd).add contDiffAt_const).div_const _
    exact h.contMDiffAt.comp p (hg p)
  refine ⟨V,j,⟨⟨_,hlog⟩,Subtype.ext (funext fun p ↦ ?_)⟩,⟨⟨x,hx⟩,hw,rfl⟩⟩
  apply Additive.toMul.injective
  apply Units.ext
  exact AnnularExponential.logAt_apply ha (y.val (i p)).toMul.ne_zero

theorem sequence_exact : (sequence E X).ShortExact := by
  have h := exact_of_sections (sequence E X) (by
    intro U x y h
    apply Subtype.ext
    funext p
    exact Int.cast_injective (α := ℂ) (congrArg
      (fun z : (smoothValues E X).group U.unop ↦ z.val p) h)) (by
    intro U y hy
    let z := Difference.integerPart ∘ y.val
    have hz : ((↑) : ℤ → ℂ) ∘ z = y.val := by
      funext p
      have he := congrArg (fun v : (smoothUnits E X).group U.unop ↦ v.val p) hy
      exact Difference.integerPart_eq (congrArg Additive.toMul he)
    have hc : Continuous z := Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
      (hz.symm ▸ (show Continuous y.val from ContMDiff.continuous y.property))
    exact ⟨⟨z,fun _ ↦ (isOpen_discrete _).preimage hc⟩,Subtype.ext hz⟩)
  exact ShortComplex.ShortExact.mk' h.1 h.2 (exp_epi E X)

end SmoothExponentialSequence

end ANNS.ChapterII
