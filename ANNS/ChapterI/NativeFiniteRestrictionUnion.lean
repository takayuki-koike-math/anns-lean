module

public import ANNS.ChapterI.NativeOpenFlatShrink
public import ANNS.ChapterI.FiniteRangeReduction

/-! # The finite range estimate on the union of two smaller opens -/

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



local instance finiteRestrSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance finiteRestrSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance finiteRestrCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance finiteRestrCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance finiteRestrAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance finiteRestrModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

abbrev FiniteRestriction (p : ℕ) (U W : Opens M) (h : U ≤ W) :=
  FiniteDimensional ℂ (cohomologyRestriction c hc A U W h p).range

variable {U V W U' V' : Opens M}

theorem finiteRestriction_mono (p : ℕ) (h : U ≤ V) (k : V ≤ W)
    (hV : FiniteRestriction c hc A p V W k) :
    FiniteRestriction c hc A p U W (h.trans k) := by
  have he : cohomologyRestriction c hc A U W (h.trans k) p=
      (cohomologyRestriction c hc A U V h p).comp (cohomologyRestriction c hc A V W k p) :=
    LinearMap.ext fun x ↦ (cohomologyRestriction_comp c hc A U V W h k p x).symm
  unfold FiniteRestriction
  rw [he]
  exact FiniteRangeReduction.postcomp _ _

theorem diagonal_restriction_zero (p : ℕ) (hu : U ≤ W) (hv : V ≤ W)
    (x : Cohomology c hc A W p)
    (hu₀ : cohomologyRestriction c hc A U W hu p x=0)
    (hv₀ : cohomologyRestriction c hc A V W hv p x=0) :
    diagonalOnQuotients c hc A U V p
      (cohomologyRestriction c hc A (U ⊔ V) W (sup_le hu hv) p x)=0 := by
  rw [diagonalOnQuotients_apply,cohomologyRestriction_comp,cohomologyRestriction_comp,hu₀,hv₀]
  rfl

theorem finiteRestriction_union_zero (hu : U ≤ W) (hv : V ≤ W)
    (hU : FiniteRestriction c hc A 0 U W hu) (hV : FiniteRestriction c hc A 0 V W hv) :
    FiniteRestriction c hc A 0 (U ⊔ V) W (sup_le hu hv) := by
  apply FiniteRangeReduction.on_kernel _ (cohomologyRestriction c hc A U W hu 0)
    (cohomologyRestriction c hc A V W hv 0) ⊥
  intro x hx hy
  apply (Submodule.mem_bot ℂ).mpr
  apply diagonal_zero_injective c hc A U V
  rw [map_zero]
  exact diagonal_restriction_zero c hc A 0 hu hv x hx hy

variable [T2Space M] [SigmaCompactSpace M]

theorem finiteRestriction_union_succ (p : ℕ) (hu : U ≤ W) (hv : V ≤ W)
    (hU : FiniteRestriction c hc A (p+1) U W hu) (hV : FiniteRestriction c hc A (p+1) V W hv)
    (hu' : U' ≤ U) (hv' : V' ≤ V)
    (hI : FiniteRestriction c hc A p (U' ⊓ V') (U ⊓ V) (inf_le_inf hu' hv')) :
    FiniteRestriction c hc A (p+1) (U' ⊔ V') W ((sup_le_sup hu' hv').trans (sup_le hu hv)) := by
  let f := cohomologyRestriction c hc A (U' ⊓ V') (U ⊓ V) (inf_le_inf hu' hv') p
  let g := connectingOnQuotients c hc A U' V' p
  have hfg := FiniteRangeReduction.postcomp f g
  apply FiniteRangeReduction.on_kernel _ (cohomologyRestriction c hc A U W hu (p+1))
    (cohomologyRestriction c hc A V W hv (p+1)) (g.comp f).range
  intro x hx hy
  have hmem : cohomologyRestriction c hc A (U ⊔ V) W (sup_le hu hv) (p+1) x ∈
      (connectingOnQuotients c hc A U V p).range := by
    rw [exact_quotients_at_union]
    exact diagonal_restriction_zero c hc A (p+1) hu hv x hx hy
  obtain ⟨z,hz⟩ := hmem
  refine ⟨z,?_⟩
  exact (connectingOnQuotients_shrink c hc A hu' hv' p z).trans
    ((congrArg (cohomologyRestriction c hc A (U' ⊔ V') (U ⊔ V) (sup_le_sup hu' hv') (p+1)) hz).trans
      (cohomologyRestriction_comp c hc A (U' ⊔ V') (U ⊔ V) W (sup_le_sup hu' hv') (sup_le hu hv) (p+1) x))

end ANNS.NativeOpenFlat
