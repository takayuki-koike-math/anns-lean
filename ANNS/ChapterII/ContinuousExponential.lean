module

public import ANNS.ChapterII.ContinuousCechAcyclic
public import ANNS.ChapterII.TransitionExact
public import ANNS.ChapterI.LineCommon

/-! # ANNS II.3.86. The short exact continuous exponential sequence -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace ExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {n : ℕ}

open ANNS.LineClass Transition OrderedCech.TopologicalComparison

abbrev units (X : TopCat.{0}) := (continuousValues X UnitGroup).sheaf

def incl (X : TopCat.{0}) : GX X ℤ ⟶ scalars X :=
  (locallyConstant X ℤ).map (continuousValues X ℂ) (Int.castAddHom ℂ)
    (fun hf ↦ IsLocallyConstant.continuous (IsLocallyConstant.comp hf _))

def exponential (X : TopCat.{0}) : scalars X ⟶ units X :=
  (continuousValues X ℂ).map (continuousValues X UnitGroup) AnnularExponential.expHom
    (fun hf ↦ (show Continuous AnnularExponential.expHom from continuous_Exp).comp hf)

def sequence (X : TopCat.{0}) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (incl X) (exponential X) (by
    ext U x
    apply Subtype.ext
    funext p
    exact congrArg Additive.ofMul (exp_int (x.val p)))

theorem exp_epi (X : TopCat.{0}) : Epi (exponential X) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U y x hx
  let g : U → ℂˣ := fun p ↦ (y.val p).toMul
  have hg : Continuous g := y.property
  obtain ⟨W,D,hW,hw,_,hd,he⟩ := ANNS.LineClass.local_log isOpen_univ hg.continuousOn
    ⟨x,hx⟩ (Set.mem_univ _)

  let V : Opens X := ⟨Subtype.val '' W,U.isOpen.isOpenMap_subtypeVal _ hW⟩
  have j : V ≤ U := by rintro _ ⟨p,_,rfl⟩; exact p.property
  let i := homOfLE j
  have hi (p : V) : i p ∈ W := by
    obtain ⟨q,hq,e⟩ := p.property
    rwa [show i p = q from Subtype.ext e.symm]
  have cont : Continuous (D ∘ i) :=
    hd.comp_continuous (Opens.isOpenEmbedding_of_le j).continuous hi
  refine ⟨V,j,⟨⟨D ∘ i,cont⟩,Subtype.ext (funext fun p ↦ ?_)⟩,⟨⟨x,hx⟩,hw,rfl⟩⟩
  exact congrArg Additive.ofMul (he (i p) (hi p))

theorem sequence_exact (X : TopCat.{0}) : (sequence X).ShortExact := by
  have h := exact_of_sections (sequence X) (by
    intro U x y h
    apply Subtype.ext
    funext p
    exact Int.cast_injective (α := ℂ) (congrArg
      (fun z : (continuousValues X ℂ).group U.unop ↦ z.val p) h)) (by
    intro U y hy
    let z := Difference.integerPart ∘ y.val
    have hz : ((↑) : ℤ → ℂ) ∘ z = y.val := by
      funext p
      have he := congrArg (fun v : (continuousValues X UnitGroup).group U.unop ↦ v.val p) hy
      exact Difference.integerPart_eq (congrArg Additive.toMul he)
    have hc : Continuous z := Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
      (hz.symm ▸ (show Continuous y.val from y.property))
    exact ⟨⟨z,fun _ ↦ (isOpen_discrete _).preimage hc⟩,Subtype.ext hz⟩)
  exact ShortComplex.ShortExact.mk' h.1 h.2 (exp_epi X)

end ExponentialSequence

end ANNS.ChapterII
