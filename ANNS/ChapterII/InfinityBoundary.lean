module

public import ANNS.ChapterII.InfinityGerm

/-! # ANNS II.3.72–73. A compact representative of the boundary at infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


open CompactSequence (outside reverse)
set_option maxRecDepth 4096

abbrev endConnecting (q : ℕ) : EndH F q →ₗ[ℂ] (Hc X (q+1)).obj F :=
  ((toComplex X).map (Localization.connecting (Coeff X) F q)).hom

include k in
def endBoundary (q : ℕ) :
    D.AtInfinity q →ₗ[ℂ] D.CompactCohomology (q+1) :=
  (D.compactlySupported k (q+1)).toLinearMap.comp
    ((endConnecting (F := F) q).comp (D.endCompare k q).symm.toLinearMap)

theorem endBoundary_compare (q : ℕ) (x : EndH F q) :
    D.endBoundary k q (D.endCompare k q x) =
      D.compactlySupported k (q+1) (endConnecting q x) := by
  simp only [endBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem endBoundary_leg (C : Compacts X) (q : ℕ) (x : (OpenH (outside C) q).obj F) :
    D.endBoundary k q (D.endLeg C q (D.localCompare k (outside C) q x)) =
      D.compactlySupported k (q+1) (Localization.fromStage (Coeff X) F C q x) := by
  have he : D.endCompare k q (Localization.leg (Coeff X) F C q x) =
      D.endLeg C q (D.localCompare k (outside C) q x) :=
    ConcreteCategory.congr_hom (D.endIso_leg k C q) x
  rw [← he,endBoundary_compare]
  apply congrArg (D.compactlySupported k (q+1))
  exact ConcreteCategory.congr_hom (Localization.leg_boundary (Coeff X) F C q) x

abbrev compactComplex := D.sections (Γc X)

theorem compact_d (q : ℕ) (s : D.Compact q) :
    (D.compactComplex).d q (q+1) s = D.δc q s := by
  change (Γc X).map (D.K.d q (q+1)) s = _
  rw [D.K_d]
  rfl

abbrev CompactCycles (q : ℕ) := NonnegativeCohomology.cycles D.δc q
def compactClass (q : ℕ) := NonnegativeCohomology.classOf D.δc D.sqc q

theorem endBoundary_class (C : Compacts X) (q : ℕ)
    (s : D.OpenCycles (outside C) q) (b : (D.P q).obj ⊤)
    (hb : D.restrictOpen (le_top : outside C ≤ ⊤) q b = s.val)
    (z : D.CompactCycles (q+1)) (hz : z.val.val = D.δ q b) :
    D.endBoundary k q (D.endLeg C q (D.openClass _ q s)) = D.compactClass (q+1) z := by
  let h := smooth_term_compact_acyclic 𝓘(ℝ,E) X ⊤ k
  have hd : (D.sections (Γ X)).d q (q+1) b = D.δ q b := D.open_d ⊤ q b
  have hc : D.compactComplex.d (q+1) (q+2) z.val = 0 :=
    (D.compact_d (q+1) z.val).trans z.property
  rw [← D.local_class k,endBoundary_leg]
  have he := Localization.boundary_section (Coeff X) (outside C) (D.fine_res k)
    (D.computes k (outside C)) (Localization.compact_supports C) h q s.val
    (D.open_closed _ q s) b hb z.val hc (hz.trans hd.symm)
  refine (congrArg (D.compactModel.homology D.sqc (q+1)) he).trans ?_
  let L := D.compactComplex
  exact D.compactModel.homology_class D.sqc (q+1)
    (L.cyclesMk (i := q+1) z.val (q+2) (by simp) hc) z (L.i_cyclesMk _ _ _ _)

end ANNS.ChapterII.LocalDeRham.Diagram
