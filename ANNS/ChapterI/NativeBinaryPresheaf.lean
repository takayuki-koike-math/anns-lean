module

public import ANNS.ChapterI.NativeRestrictionContractible
public import ANNS.ChapterI.NativeOpenMayerVietoris
public import ANNS.ChapterI.BinaryOpenPresheaf

/-! # Exact two-open sequences for native forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))



local instance nativeBinarySpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance nativeBinarySpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance nativeBinaryCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance nativeBinaryCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance nativeBinaryAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance nativeBinaryModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

open LinearOpenPresheaf

variable [T2Space M] [SigmaCompactSpace M]

theorem binary_primal (p : ℕ) : (NativePrimalPresheaf.presheaf A p).Binary where
  empty := ⟨fun α β ↦ Open.ext A (fun _ hx ↦ False.elim hx)⟩
  sep U V x y h k := Open.diagonal_injective A U V p (Prod.ext h k)
  glue U V x y h := by
    have hmem : (x,y) ∈ (Open.diagonal A U V p).range := by
      rw [Open.range_diagonal]
      exact sub_eq_zero.mpr h
    obtain ⟨z,hz⟩ := hmem
    exact ⟨z,congrArg Prod.fst hz,congrArg Prod.snd hz⟩
  split U V z := by
    obtain ⟨x,hx⟩ := Open.difference_surjective A U V p z
    exact ⟨x.1,x.2,hx⟩

end ANNS.NativeOpenFlat
