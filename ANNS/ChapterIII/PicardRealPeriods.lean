module

public import ANNS.ChapterIII.PicardPeriodGroup
public import ANNS.ChapterIII.UedaIntegralKernel
public import ANNS.ChapterIII.UedaRealAction

/-! # ANNS III.2.138. Change of constants, exponentiation and the unitary class in Picard cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open LocalCoordinates Coherence ANNS.ChapterII.SheafModules
open QuotientCoherence (germAt germAt_res)
open Potentials.FlatLines (loc hol inclusion sheafI sheafI_map sheaf_injective)
variable {R : LocRingSpC} {x : R.space} {U : Opens R.space}

theorem exp_scalar {z w : LocalRing R x} (g : Graph z w) {c : ℂ}
    (h : z = scalar R x c) : w = scalar R x (e0 c) := by
  obtain ⟨u,_,he⟩ := g.difference
  rw [h,scalar_value,sub_self,zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem turn_square (h : IsComplexSpace R) :
    change R.space.toTopCat turn ≫ inclusion R = reals R ≫ exponential h := by
  ext V s
  let t : Constants R ℝ V.unop := s
  let u := (change R.space.toTopCat turn).hom.app V s
  apply Additive.toMul.injective
  apply Units.ext
  change Potentials.FlatLines.scalar R u = exp h (constantsOn R Complex.ofRealHom.toAddMonoidHom _ t)
  apply TopCat.Presheaf.section_ext R.space.sheaf
  intro p hp
  let y : V.unop := ⟨p,hp⟩
  exact (Potentials.FlatLines.scalar_germ u y).trans
    (exp_scalar (on_exp h _ y) (constants_germ R Complex.ofRealHom.toAddMonoidHom t y)).symm

theorem integral_square (R : LocRingSpC) :
    change R.space.toTopCat integral ≫ reals R = integers R := by
  ext V s
  apply TopCat.Presheaf.section_ext R.space.sheaf
  intro p hp
  let y : V.unop := ⟨p,hp⟩
  refine (constants_germ R Complex.ofRealHom.toAddMonoidHom
    ((change R.space.toTopCat integral).hom.app V s) y).trans ?_
  refine Eq.trans ?_ (constants_germ R (Int.castAddHom ℂ) s y).symm
  exact congrArg (scalar R p) (Complex.ofReal_intCast _)

abbrev realMap (R : LocRingSpC) := Sheaf.H.map (reals R) 1

theorem real_integral (R : LocRingSpC) (k : Class R.space.toTopCat ℤ) :
    realMap R (onClass _ integral k) = integralPeriods R k := by
  unfold realMap onClass integralPeriods
  rw [← Sheaf.H.map_comp_apply,integral_square]

theorem real_to_pic (h : IsComplexSpace R) (z : Class R.space.toTopCat ℝ) :
    toPic h (realMap R z) = sheafI R (onClass _ turn z) := by
  apply (picIso R).injective
  rw [picIso_toPic]
  refine Eq.trans ?_ (sheafI_map (onClass R.space.toTopCat turn z)).symm
  unfold realMap onClass
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,turn_square]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
