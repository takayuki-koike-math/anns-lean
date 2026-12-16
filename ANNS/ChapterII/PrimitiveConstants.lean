module

public import ANNS.ChapterII.PrimitiveComparison
public import ANNS.ChapterI.NativeIdentityCechComparison

/-! # ANNS II.3.84. Constancy on contractible intersections

The Cech cochain correspondence uses the actual constant-section map.
There is no chart-subordination condition on the good cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)
    (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
open NativeIdentityFlat
open scoped Classical

/-- On a contractible open, the literal constant-section map is injective by
point evaluation. I.8.43 in degree zero then makes it surjective. -/
theorem constants_surjective (W : Opens M) [ContractibleSpace W] :
    Surjective (constantCycles c hc A ht W) := by
  let e : (NativeOpenFlat.d c hc A W 0).ker ≃ₗ[ℂ] (Fin r → ℂ) :=
    (Submodule.quotEquivOfEqBot _ rfl :
      NativeOpenFlat.Cohomology c hc A W 0 ≃ₗ[ℂ] (NativeOpenFlat.d c hc A W 0).ker).symm.trans
      (NativeOpenFlat.contractibleZeroEquiv c hc A W)
  have hi : Injective (constantCycles c hc A ht W) := by
    intro v w h
    obtain ⟨x⟩ := (inferInstance : Nonempty W)
    have h' := congrArg (fun a : (NativeOpenFlat.d c hc A W 0).ker ↦
      a.val.val x.val (fun i : Fin 0 ↦ i.elim0)) h
    change (constantForm c hc A ht W v).val x.val _ = (constantForm c hc A ht W w).val x.val _ at h'
    rw [constantForm_apply c hc A ht W _ x.property,constantForm_apply c hc A ht W _ x.property] at h'
    exact h'
  let T := e.toLinearMap.comp (constantCycles c hc A ht W)
  have hs : Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    (e.injective.comp hi)
  intro a
  obtain ⟨v,hv⟩ := hs (e a)
  exact ⟨v,e.injective hv⟩

variable
    (hU : ∀ q (t : Fin (q+1) → κ), (intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

def constants (q : ℕ) :
    CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q ≃ₗ[ℂ]
      parallelCochains c hc A U q :=
  LinearEquiv.ofBijective ((constantCochain c hc A ht U q).codRestrict _
    (constantCochain_closed c hc A ht U q)) (by
    constructor
    · exact fun _ _ h ↦ constantCochain_injective c hc A ht U q (congrArg Subtype.val h)
    · intro a
      have hex (t : CechCochains.Tuple (fun i ↦ (U i : Set M)) q) :
          ∃ v, constantForm c hc A ht (intersection U t.val) v = a.val t.val := by
        let := hU q t.val t.property
        obtain ⟨v,hv⟩ := constants_surjective c hc A ht (intersection U t.val)
          ⟨a.val t.val,congrFun a.property t.val⟩
        exact ⟨v,congrArg Subtype.val hv⟩
      choose b hb using hex
      refine ⟨b,Subtype.ext ?_⟩
      funext t
      change constantCochain c hc A ht U q b t = a.val t
      by_cases h : (intersection U t : Set M).Nonempty
      · rw [constantCochain_apply c hc A ht U q b ⟨t,h⟩]
        exact hb ⟨t,h⟩
      · change (if h : (intersection U t : Set M).Nonempty then _ else 0) = a.val t
        rw [dite_eq_right h]
        exact (empty_component A U 0 q a.val t h).symm)

theorem constants_d (q : ℕ) (b : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q) :
    constants c hc A U ht hU (q+1)
        (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ) q b) =
      parallelCoboundary c hc A U q (constants c hc A U ht hU q b) :=
  Subtype.ext (constantCochain_coboundary c hc A ht U q b)

def constantsH (q : ℕ) :
    CechComplexCoefficients.Cohomology (fun i ↦ (U i : Set M)) (Fin r → ℂ) q ≃ₗ[ℂ]
      ParallelCohomology c hc A U q :=
  NonnegativeCohomology.cohomologyEquiv
    (CechComplexCoefficients.differential (fun i ↦ (U i : Set M)) (Fin r → ℂ))
    (CechComplexCoefficients.differential_square (fun i ↦ (U i : Set M)) (Fin r → ℂ))
    (parallelCoboundary c hc A U) (parallelCoboundary_square c hc A U)
    (constants c hc A U ht hU) (constants_d c hc A U ht hU) q

end ANNS.ChapterII.Primitive
