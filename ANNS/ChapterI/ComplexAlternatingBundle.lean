module

public import ANNS.ChapterI.ComplexHomBundle
public import ANNS.ChapterI.FiniteFormModel
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-! # The complex structure on real alternating-form bundles

Real alternating maps with values in a complex bundle form a complex vector
bundle. Its topology and real smooth structure are the actual mathlib bundle
structures; only complex fiberwise linearity and transition continuity are added.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ComplexBundle

variable {M F G κ : Type*} [TopologicalSpace M] [Fintype κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    {B D : M → Type*}
    [∀ x,AddCommGroup (B x)] [∀ x,Module ℝ (B x)] [∀ x,TopologicalSpace (B x)]
    [∀ x,NormedAddCommGroup (D x)] [∀ x,NormedSpace ℂ (D x)]
    [∀ x,NormedSpace ℝ (D x)] [∀ x,IsScalarTower ℝ ℂ (D x)]
    [TopologicalSpace (TotalSpace F B)] [TopologicalSpace (TotalSpace G D)]
    [FiberBundle F B] [VectorBundle ℝ F B]
    [FiberBundle G D] [VectorBundle ℂ G D] [VectorBundle ℝ G D]

instance alternatingTrivialization_complexLinear (e : Trivialization F (π F B))
    (f : Trivialization G (π G D)) [MemTrivializationAtlas e] [MemTrivializationAtlas f] :
    (e.continuousAlternatingMap ℝ κ f).IsLinear ℂ := by
  refine ⟨fun x hx ↦ ?_⟩
  have hx' : x ∈ e.baseSet ∩ f.baseSet := hx
  constructor
  · intro L K
    ext v
    change (f.continuousLinearMapAt ℝ x) ((L+K) ((e.symmL ℝ x) ∘ v))=_
    simp only [ContinuousAlternatingMap.add_apply,map_add]
    rfl
  · intro z L
    ext v
    change (f.continuousLinearMapAt ℝ x) (z • L ((e.symmL ℝ x) ∘ v))=
      z • (f.continuousLinearMapAt ℝ x) (L ((e.symmL ℝ x) ∘ v))
    rw [f.continuousLinearMapAt_apply_of_mem ℝ hx'.2,f.continuousLinearMapAt_apply_of_mem ℝ hx'.2]
    exact (f.linear ℂ hx'.2).map_smul z _

instance alternatingAtlas_complexLinear
    (e : Trivialization (F [⋀^κ]→L[ℝ] G)
      (π (F [⋀^κ]→L[ℝ] G) (fun x ↦ B x [⋀^κ]→L[ℝ] D x)))
    [atlas : MemTrivializationAtlas e] : e.IsLinear ℂ := by
  rcases atlas.out with ⟨p,hp,rfl⟩
  rcases hp with ⟨e,f,he,hf,rfl⟩
  let _ : MemTrivializationAtlas e := he
  let _ : MemTrivializationAtlas f := hf
  exact alternatingTrivialization_complexLinear e f

theorem alternatingVectorBundle :
    VectorBundle ℂ (F [⋀^κ]→L[ℝ] G) (fun x ↦ B x [⋀^κ]→L[ℝ] D x) := by
  let _ := ExteriorPairing.finiteDimensional_form (E := F) (F := G) (κ := κ)
  refine { trivialization_linear' := fun e ↦ alternatingAtlas_complexLinear e
           continuousOn_coordChange' := ?_ }
  intro e e' he he'
  have hc := (recoverComplexLinearMap (F [⋀^κ]→L[ℝ] G) (F [⋀^κ]→L[ℝ] G)).continuous.comp_continuousOn
    (continuousOn_coordChange ℝ e e')
  apply hc.congr
  intro x hx
  dsimp only [Function.comp_def]
  rw [← coordChange_restrict e e' hx]
  exact (recoverComplexLinearMap_restrict _ _ _).symm

end ANNS.ComplexBundle
