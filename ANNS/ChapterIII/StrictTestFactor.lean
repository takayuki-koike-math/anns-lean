module

public import ANNS.ChapterIII.StrictTestUnique

/-! # ANNS III.2.71–72. Scheme theoretic factorization through a reduced strict transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}

theorem vanish (h : IsComplexSpace T) (hi : Modules.Invertible J.asModule)
    (ho : ∀ z : T.space, z ∉ J.support →
      I.atPoint (f.val.base z) ≤ RingHom.ker (sharp f z)) :
    I.Vanishes f := by
  apply (I.vanishes_stalk f).mpr
  intro y a ha
  obtain ⟨U,hu,s,hs,rfl⟩ := (I.mem_atPoint a).mp ha
  change read f s y hu = 0
  rw [read_app]
  apply detect h hi
  intro z hz
  rw [← read_app]
  exact ho z.val hz (I.germ_mem z.property hs)

/-- A lift to the ambient modification necessarily factors through
the reduced strict transform, on arbitrary complex test spaces. -/
theorem strict_vanish (a : Over π I.support) (hw : AnalyticSubset R W)
    (b : S ⟶ T) (h : IsComplexSpace S)
    (hi : Modules.Invertible (extendIdeal (b ≫ π) I).asModule)
    (he : (vanishing R W).Vanishes (b ≫ π)) :
    (vanishing T (strict π I.support W)).Vanishes b := by
  apply vanish h hi
  rw [extend_support]
  intro z hz
  rw [SurfaceDescent.Curve.strict_away (y := b.val.base z) a hw hz]
  apply Ideal.map_le_iff_le_comap.mpr
  intro u hu
  have ht : sharp (b ≫ π) z u = 0 :=
    ((vanishing R W).vanishes_stalk _).mp he z hu
  rw [sharp_comp] at ht
  exact ht

theorem strict_lift (a : Over π I.support) (hw : AnalyticSubset R W)
    (b : S ⟶ R) (h : IsComplexSpace S)
    (hi : Modules.Invertible (extendIdeal b I).asModule)
    (he : (vanishing R W).Vanishes b) (hl : ∃ u : S ⟶ T, u ≫ π = b) :
    ∃! u : S ⟶ (vanishing T (strict π I.support W)).object,
      u ≫ (vanishing T (strict π I.support W)).inclusionMap ≫ π = b := by
  obtain ⟨u,rfl⟩ := hl
  let Q := vanishing T (strict π I.support W)
  obtain ⟨v,hv,hv'⟩ := (Q.universal u).mp (strict_vanish a hw u h hi he)
  refine ⟨v,(Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) hv),?_⟩
  intro w hw'
  exact hv' w (unique a (u ≫ π) h hi ((Category.assoc _ _ _).trans hw') rfl)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
