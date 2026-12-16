module

public import ANNS.ChapterII.PeriodEdgePull
public import ANNS.ChapterII.TopologicalComparison

/-! # ANNS II.3.81–84. Representatives of the ordinary singular comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)


abbrev patches := SmallSingular.inSubset M ∘ sets U
abbrev ordinary (m : ℕ) := SC (SmallSingular.singular M) m
def singularClass (m : ℕ) (a : ordinary (M := M) m) :=
  Integral.SimplicialCochains.ordinaryCohomologyEquiv (SmallSingular.singular M) ℂ m
    (scClass _ m a)

theorem exists_ordinary (m : ℕ) (x : AlgebraicTopology.SingularCohomology M ℂ m) :
    ∃ a, singularClass (M := M) m a = x := by
  obtain ⟨y,rfl⟩ := (Integral.SimplicialCochains.ordinaryCohomologyEquiv
    (SmallSingular.singular M) ℂ m).surjective x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨a,rfl⟩

variable (hu : iSup U = ⊤) (hU : Good U)

def constantEntry (m : ℕ) (z : cycles U ℂ m) :=
  single (Terms (patches U)) m 0 (Integral.SmallSingular.constantCochain M (sets U) ℂ m z.val)

theorem constant_class (m : ℕ) (z : cycles U ℂ m) :
    ∃ y : TC (patches U) m, y.val = constantEntry U m z ∧
      Integral.SmallSingular.goodCoverConstantTotalEquiv M (sets U) ℂ hU m
        (Submodule.Quotient.mk z) = cls (patches U) m y := by
  let K := signedDiagram (patches U) ℂ
  refine ⟨⟨constantEntry U m z, ?_⟩,rfl,rfl⟩
  constructor
  · exact single_diagonal (Terms (patches U)) m 0 _
  · let w := Integral.SmallSingular.constantCochain M (sets U) ℂ m z.val
    change K.d (single (Terms (patches U)) m 0 w) = 0
    rw [K.d_single]
    change single (Terms (patches U)) (m+1) 0 (coboundary (patches U) ℂ 0 m w) +
      single (Terms (patches U)) m 1 ((-1 : ℤ)^m • differential (patches U) ℂ 0 m w)=0
    have hv : differential (patches U) ℂ 0 m w = 0 :=
      Integral.SmallSingular.constantCochain_closed M _ ℂ _ _
    have hh : coboundary (patches U) ℂ 0 m w = 0 := by
      unfold w patches
      rw [← Integral.SmallSingular.constantCochain_coboundary,
        show Integral.CechComplexCoefficients.differential (sets U) ℂ m z.val = 0 from z.property,
        map_zero]
    rw [hh,hv,smul_zero,single_zero,single_zero,add_zero]

theorem singular_total (m : ℕ) (a : ordinary (M := M) m) (z : cycles U ℂ m)
    (e : singularToCech hu hU ℂ m (singularClass m a) = cl _ (closed z)) :
    ∃ y : TC (patches U) m, y.val = constantEntry U m z ∧
      unionTotalEquiv (patches U) ℂ m (scClass _ m (pull (union (patches U)).ι m a)) =
        cls (patches U) m y := by
  obtain ⟨y,hy,he⟩ := constant_class U hU m z
  refine ⟨y,hy,?_⟩
  have h := (nerveEquiv hU.connected ℂ m).injective
    (show (nerveEquiv hU.connected ℂ m) _ =
       (nerveEquiv hU.connected ℂ m) (Submodule.Quotient.mk z) from e)
  change Integral.SmallSingular.goodCoverCechEquiv M (sets U) ℂ hU m
    (Integral.SmallSingular.ordinaryRestriction M (sets U) ℂ m (singularClass m a)) = _ at h
  rw [Integral.SmallSingular.ordinaryRestriction,singularClass,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,pull_class] at h
  rw [← he,← h,Integral.SmallSingular.goodCoverCechEquiv_via_total]
  rfl

theorem smooth_total {Y : SSet.{0}} (f : Y ⟶ SmallSingular.singular M)
    (m : ℕ) (a : ordinary (M := M) m) (z : cycles U ℂ m)
    (e : singularToCech hu hU ℂ m (singularClass m a) = cl _ (closed z)) :
    ∃ y : TC (family (patches U) f) m,
      y.val = single (Terms (family (patches U) f)) m 0
        (restriction (patches U) f 0 m
          (Integral.SmallSingular.constantCochain M (sets U) ℂ m z.val)) ∧
      unionTotalEquiv (family (patches U) f) ℂ m
          (scClass _ m (pull (union (family (patches U) f)).ι m (pull f m a))) =
        cls (family (patches U) f) m y := by
  obtain ⟨y,hy,he⟩ := singular_total U hu hU m a z e
  let g := restrictionHom (patches U) f
  rw [← restriction_total,he]
  refine ⟨⟨g.ambient y.val,g.ambient_total _ _ y.property.1,?_⟩,?_,rfl⟩
  · change (signedDiagram (family (patches U) f) ℂ).d (g.ambient y.val) = 0
    rw [g.ambient_d,show (signedDiagram (patches U) ℂ).d y.val = 0 from y.property.2,map_zero]
  · change g.ambient y.val = _
    rw [hy]
    exact g.ambient_single m 0 _

end ANNS.ChapterII.CechPeriod
