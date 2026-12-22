module

public import ANNSUedaBridge.CechFinal
public import ANNSUedaBridge.StableQuotient

/-! # ANNS IV.1.36. Image and quotient isomorphisms without separation of the two stages. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open scoped QuotientGroup
namespace TwoStage
variable {E F G : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℂ G] [T2Space G]
    [FiniteDimensional ℂ G]
    (r : E →ₗ[ℂ] F) (f : E →ₗ[ℂ] G) (g : F →ₗ[ℂ] G)
omit [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [IsTopologicalAddGroup G] [ContinuousSMul ℂ G] [T2Space G]
    [FiniteDimensional ℂ G] in
/-- No Hausdorff hypothesis on either finite-stage quotient. -/
theorem image_iff (he : ∀ x,g (r x) = f x) (h : f.ker = r.ker) (hs : Surjective f) :
    Bijective (g.comp r.range.subtype) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨_,x,rfl⟩ hx
    have hz : x ∈ f.ker := (he x).symm.trans hx
    rw [h] at hz
    exact Subtype.ext hz
  intro x
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨⟨_,y,rfl⟩,he y⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
def imageIso (he : ∀ x,g (r x) = f x) (h : f.ker = r.ker) (hs : Surjective f)
    (hg : Continuous g) : r.range ≃L[ℂ] G := by
  let e := LinearEquiv.ofBijective _ (image_iff r f g he h hs)
  exact { e with
          continuous_toFun := hg.comp continuous_subtypeVal
          continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
theorem imageIso_apply (he : ∀ x,g (r x) = f x) (h : f.ker = r.ker) (hs : Surjective f)
    (hg : Continuous g) (x : r.range) : imageIso r f g he h hs hg x = g x := rfl

def quotientIso (hr : Continuous r) (e : r.range ≃L[ℂ] G) :
    (E ⧸ r.ker) ≃L[ℂ] r.range := by
  haveI : FiniteDimensional ℂ r.range := FiniteDimensional.of_injective e.toLinearMap e.injective
  haveI : T2Space r.range := T2Space.of_injective_continuous e.injective e.continuous
  refine { r.quotKerEquivRange with
           continuous_invFun := r.quotKerEquivRange.symm.toLinearMap.continuous_of_finiteDimensional
           continuous_toFun := ?_ }
  apply r.ker.isQuotientMap_mkQ.continuous_iff.mpr
  exact hr.subtype_mk (fun x => LinearMap.mem_range_self _ x)

omit [IsTopologicalAddGroup G] [ContinuousSMul ℂ G] in
theorem quotientIso_apply (hr : Continuous r) (e : r.range ≃L[ℂ] G) (x : E) :
    (quotientIso r hr e (r.ker.mkQ x)).val = r x := rfl

end TwoStage

end
end ANNS.ChapterIV.JetTopology
