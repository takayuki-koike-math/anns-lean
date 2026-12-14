module

public import ANNS.ChapterI.NativeOpenMayerVietoris
public import ANNS.ChapterI.ManifoldCompactCutoff

/-! # Extension of a local native bundle form near a prescribed compact set

Multiplication by the constructed cutoff gives an actual global smooth
form agreeing with the local form on a neighborhood of each point of K.
For fixed K this extension is complex linear. The local form need not
extend smoothly across the boundary of its original open domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (U : Opens M) (K : Compacts M) (hKU : (K : Set M) ⊆ U)

def compactExtension (p : ℕ) : Space A U p →ₗ[ℂ] Forms A p where
  toFun α := ⟨fun x ↦ (ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).weight x • α.val x,by
    apply (smoothOn_top_iff A _).mp
    apply smoothOn_weighted A ⊤ U α.val
    · simpa only [top_inf_eq] using α.property.1
    · exact (ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).smooth.contMDiffOn
    · intro x _ hx
      exact (ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).zero_away x hx⟩
  map_add' α β := by
    apply Subtype.ext
    funext x
    exact smul_add _ _ _
  map_smul' z α := by
    apply Subtype.ext
    funext x
    change (ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).weight x • (z • α.val x)=
      z • ((ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).weight x • α.val x)
    exact smul_comm _ z (α.val x)

theorem compactExtension_apply (p : ℕ) (α : Space A U p) (x : M) :
    (compactExtension A U K hKU p α).val x=
      (ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).weight x • α.val x := rfl

theorem compactExtension_eventuallyEq (p : ℕ) (α : Space A U p) {x : M} (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x,(compactExtension A U K hKU p α).val y=α.val y := by
  filter_upwards [(ManifoldOpenPartitions.compactCutoff (E := E) U K hKU).one_near x hx] with y hy
  rw [compactExtension_apply]
  change _=1 at hy
  rw [hy,one_smul]

theorem compactExtension_on (p : ℕ) (α : Space A U p) {x : M} (hx : x ∈ K) :
    (compactExtension A U K hKU p α).val x=α.val x :=
  (compactExtension_eventuallyEq A U K hKU p α hx).self_of_nhds

end ANNS.BundleConnection.Primal.Open
