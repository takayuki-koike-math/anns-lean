module

public import ANNS.ChapterI.CompactCohomologyFinite

/-! # I.6.57 for the original diagram of Fréchet spaces

This entry point constructs the closed cycle spaces, the boundary maps,
and the induced comparison. Compactness on cycles is deduced from
compactness of the middle vertical arrow, rather than assumed separately.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.CompactCohomology
open TopologicalCohomology

section Diagram
variable {Ap Bp Cp Am Bm Cm : Type*}
variable [AddCommGroup Ap] [Module ℂ Ap] [TopologicalSpace Ap]
variable [AddCommGroup Bp] [Module ℂ Bp] [TopologicalSpace Bp]
variable [IsTopologicalAddGroup Bp]
variable [AddCommGroup Cp] [Module ℂ Cp] [TopologicalSpace Cp]
variable [AddCommGroup Am] [Module ℂ Am] [TopologicalSpace Am]
variable [AddCommGroup Bm] [Module ℂ Bm] [TopologicalSpace Bm]
variable [IsTopologicalAddGroup Bm]
variable [AddCommGroup Cm] [Module ℂ Cm] [TopologicalSpace Cm]
variable (fp : Ap →L[ℂ] Bp) (gp : Bp →L[ℂ] Cp) (hp : gp.comp fp = 0)
variable (fm : Am →L[ℂ] Bm) (gm : Bm →L[ℂ] Cm) (hm : gm.comp fm = 0)
variable (ra : Ap →L[ℂ] Am) (rb : Bp →L[ℂ] Bm) (rc : Cp →L[ℂ] Cm)
variable (ha : rb.comp fp = fm.comp ra) (hb : gm.comp rb = rc.comp gp)

/-- The middle comparison restricted to the actual cycle subspaces. -/
def cycleMap : gp.ker →L[ℂ] gm.ker :=
  (rb.comp gp.ker.subtypeL).codRestrict gm.ker (fun x ↦ by
    change gm (rb x.val) = 0
    have he := congrArg (fun t : Bp →L[ℂ] Cm ↦ t x.val) hb
    change gm (rb x.val) = rc (gp x.val) at he
    rw [he, show gp x.val = 0 from x.property, map_zero])

include ha in
omit [IsTopologicalAddGroup Bp] [IsTopologicalAddGroup Bm] in
/-- Commutativity of the left square sends boundaries to boundaries. -/
theorem boundaries_map : (boundary fp gp hp).range ≤
    (boundary fm gm hm).range.comap (cycleMap gp gm rb rc hb).toLinearMap := by
  rintro _ ⟨x, rfl⟩
  refine ⟨ra x, ?_⟩
  apply Subtype.ext
  exact (congrArg (fun t : Ap →L[ℂ] Bm ↦ t x) ha).symm

/-- The induced map between the two kernel/image cohomology spaces in ANNS. -/
def cohomologyMap : Cohomology fp gp hp →L[ℂ] Cohomology fm gm hm :=
  inducedMap (cycleMap gp gm rb rc hb) (boundary fp gp hp).range (boundary fm gm hm)
    (boundaries_map fp gp hp fm gm hm ra rb rc ha hb)

end Diagram

section Frechet
variable {Ap Bp Cp Am Bm Cm : Type*}
variable [AddCommGroup Ap] [Module ℂ Ap] [TopologicalSpace Ap]
variable [AddCommGroup Bp] [Module ℂ Bp] [UniformSpace Bp] [IsUniformAddGroup Bp]
variable [PolynormableSpace ℂ Bp] [CompleteSpace Bp] [FirstCountableTopology Bp]
variable [Module ℝ Bp] [IsScalarTower ℝ ℂ Bp] [ContinuousSMul ℂ Bp]
variable [AddCommGroup Cp] [Module ℂ Cp] [TopologicalSpace Cp] [T2Space Cp]
variable [AddCommGroup Am] [Module ℂ Am] [UniformSpace Am] [IsUniformAddGroup Am]
variable [PolynormableSpace ℂ Am] [CompleteSpace Am] [FirstCountableTopology Am]
variable [Module ℝ Am] [IsScalarTower ℝ ℂ Am] [ContinuousSMul ℝ Am]
variable [AddCommGroup Bm] [Module ℂ Bm] [UniformSpace Bm] [IsUniformAddGroup Bm]
variable [PolynormableSpace ℂ Bm] [CompleteSpace Bm] [FirstCountableTopology Bm]
variable [Module ℝ Bm] [IsScalarTower ℝ ℂ Bm] [ContinuousSMul ℂ Bm] [T2Space Bm]
variable [AddCommGroup Cm] [Module ℂ Cm] [TopologicalSpace Cm] [T2Space Cm]

/-- I.6.57(ii), directly for the original commuting diagram. No additional
compactness, completeness, or Hausdorff assumption on cohomology is needed. -/
theorem diagram_finiteDimensional_hausdorff
    (fp : Ap →L[ℂ] Bp) (gp : Bp →L[ℂ] Cp) (hp : gp.comp fp = 0)
    (fm : Am →L[ℂ] Bm) (gm : Bm →L[ℂ] Cm) (hm : gm.comp fm = 0)
    (ra : Ap →L[ℂ] Am) (rb : Bp →L[ℂ] Bm) (rc : Cp →L[ℂ] Cm)
    (ha : rb.comp fp = fm.comp ra) (hb : gm.comp rb = rc.comp gp)
    (hsurj : Surjective (cohomologyMap fp gp hp fm gm hm ra rb rc ha hb))
    (hr : IsCompactOperator rb) :
    FiniteDimensional ℂ (Cohomology fm gm hm) ∧ T2Space (Cohomology fm gm hm) ∧
      IsClosed ((boundary fm gm hm).range : Set gm.ker) := by
  let : CompleteSpace gp.ker := gp.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace gm.ker := gm.isClosed_ker.isComplete.completeSpace_coe
  let : IsUniformAddGroup gp.ker := gp.ker.toAddSubgroup.isUniformAddGroup
  let : IsUniformAddGroup gm.ker := gm.ker.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology gp.ker :=
    Topology.IsInducing.firstCountableTopology (f := gp.ker.subtype) .subtypeVal
  let : FirstCountableTopology gm.ker :=
    Topology.IsInducing.firstCountableTopology (f := gm.ker.subtype) .subtypeVal
  let : ContinuousSMul ℝ gp.ker := IsScalarTower.continuousSMul ℂ
  have hc : IsCompactOperator (cycleMap gp gm rb rc hb) :=
    (hr.comp_clm gp.ker.subtypeL).codRestrict _ gm.isClosed_ker
  exact finiteDimensional_hausdorff (cycleMap gp gm rb rc hb)
    (boundary fp gp hp).range (boundary fm gm hm)
    (boundaries_map fp gp hp fm gm hm ra rb rc ha hb) hsurj hc

end Frechet
end ANNS.CompactCohomology
