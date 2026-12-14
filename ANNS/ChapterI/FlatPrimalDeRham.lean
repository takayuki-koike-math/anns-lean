module

public import ANNS.ChapterI.FlatPrimalConnection
public import ANNS.ChapterI.OpenDeRhamCohomology

/-! # The genuine flat-bundle de Rham quotient in every degree

The connection is constructed from the locally constant Cousin cocycle.
Its square vanishes by the actual local exterior-derivative calculation.
No simply-connectedness or full chart is needed for this complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.FlatPrimalDeRham
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def d (p : ℕ) : Forms A p →ₗ[ℂ] Forms A (p+1) :=
  BundleConnection.Primal.d A (c.nativePrimalConnection hc A) p

theorem d_square (p : ℕ) (f : Forms A p) : d c hc A (p+1) (d c hc A p f)=0 := by
  apply forms_ext A
  intro j y hy
  change coordinate A (smoothD A (c.nativePrimalConnection hc A)
    (smoothD A (c.nativePrimalConnection hc A) f)).val j y=(coordinateLM A j 0) y
  rw [map_zero]
  rw [smoothD_coordinate A (c.nativePrimalConnection hc A) _ j hy,c.nativePrimal_localD hc A]
  have heq : coordinate A (smoothD A (c.nativePrimalConnection hc A) f).val j =ᶠ[𝓝 y]
      extDeriv (coordinate A f.val j) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
    rw [smoothD_coordinate A (c.nativePrimalConnection hc A) f j hz,c.nativePrimal_localD hc A]
  rw [heq.extDeriv_eq]
  exact extDeriv_extDeriv_apply ((f.property j).contDiffAt
    ((A.chart j).open_target.mem_nhds hy)) (by simp)

def cycles (p : ℕ) : Submodule ℂ (Forms A p) := (d c hc A p).ker

instance (p : ℕ) : AddCommGroup (cycles c hc A p) := (cycles c hc A p).addCommGroup
instance (p : ℕ) : Module ℂ (cycles c hc A p) := (cycles c hc A p).module

def boundary (p : ℕ) : Forms A p →ₗ[ℂ] cycles c hc A (p+1) :=
  (d c hc A p).codRestrict _ (d_square c hc A p)

def boundaries : (p : ℕ) → Submodule ℂ (cycles c hc A p)
  | 0 => ⊥
  | p+1 => (boundary c hc A p).range

def Cohomology (p : ℕ) := cycles c hc A p ⧸ boundaries c hc A p

instance (p : ℕ) : AddCommGroup (Cohomology c hc A p) := Submodule.Quotient.addCommGroup _
instance (p : ℕ) : Module ℂ (Cohomology c hc A p) := Submodule.Quotient.module _

def classOf (p : ℕ) : cycles c hc A p →ₗ[ℂ] Cohomology c hc A p := (boundaries c hc A p).mkQ

theorem classOf_surjective (p : ℕ) : Function.Surjective (classOf c hc A p) :=
  (boundaries c hc A p).mkQ_surjective

theorem classOf_eq_iff (p : ℕ) (η ζ : cycles c hc A p) :
    classOf c hc A p η=classOf c hc A p ζ ↔ η-ζ ∈ boundaries c hc A p :=
  Submodule.Quotient.eq _

def zeroEquiv : Cohomology c hc A 0 ≃ₗ[ℂ] cycles c hc A 0 :=
  Submodule.quotEquivOfEqBot _ rfl

end ANNS.FlatPrimalDeRham
