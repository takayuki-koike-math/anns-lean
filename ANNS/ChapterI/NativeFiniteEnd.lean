module

public import ANNS.ChapterI.NativeCollarRestriction
public import ANNS.ChapterI.NativeFiniteRestriction
public import ANNS.ChapterI.NativePrimalFiniteTopology

/-! # I.8.49. Finite-dimensional reduction along a topological product end

Only the end trivialization over a ray is used. No doubling, transport on
the entire cross section or finite good cover is required. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open NativeOpenFlat

def HasFiniteCore : Prop :=
  ∃ (B : Opens M) (L : Set M), IsCompact L ∧ (B : Set M) ⊆ L ∧
    ∀ p, Injective (cohomologyRestriction c hc A B ⊤ le_top p)

omit [T2Space M] [SigmaCompactSpace M] in
theorem core_compact [CompactSpace M] : HasFiniteCore c hc A := by
  refine ⟨⊤,univ,isCompact_univ,subset_univ _,?_⟩
  intro p x y he
  rwa [cohomologyRestriction_refl,cohomologyRestriction_refl] at he

theorem ordinary_finite_of_core (H : HasFiniteCore c hc A) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  obtain ⟨B,L,hL,hB,hinj⟩ := H
  let := finite_of_compact_core c hc A p B ⊤ le_top L hL hB (subset_univ _) (hinj p)
  exact (NativeOpenFlat.topCohomologyEquiv c hc A p).finiteDimensional

theorem frechet_finite_of_core (H : HasFiniteCore c hc A) (p : ℕ) :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) := by
  let := ordinary_finite_of_core c hc A H p
  exact c.primalFrechet_finite_of_algebraic hc A p

theorem core_of_collar {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    [ContractibleSpace T] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    {D : Opens M} (e : D ≃ₜ Y × T) (B : Opens M) (S : Set T) [ContractibleSpace S]
    (h : ∀ x : D, x.val ∈ B ↔ (e x).2 ∈ S) (hcov : D ⊔ B=⊤)
    (L : Set M) (hL : IsCompact L) (hB : (B : Set M) ⊆ L) :
    HasFiniteCore c hc A := by
  have H := restrictionIso_of_union c hc A B (collar_restriction c hc A e B S h F) hcov
  refine ⟨B,L,hL,hB,?_⟩
  intro p
  have t := (H p).injective
  have hEq : ∀ U : Opens M, U=B → Injective (cohomologyRestriction c hc A U ⊤ le_top p) →
      Injective (cohomologyRestriction c hc A B ⊤ le_top p) := by rintro U rfl; exact id
  exact hEq _ (top_inf_eq B) t

def raySliceEquiv (a b : ℝ) : {t : Ioi a // t.val < b} ≃ₜ Ioo a b where
  toFun t := ⟨t.val.val,t.val.property,t.property⟩
  invFun t := ⟨⟨t.val,t.property.1⟩,t.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

def upperEnd (f : M → ℝ) (hf : Continuous f) (a : ℝ) : Opens M :=
  ⟨f ⁻¹' Ioi a,isOpen_Ioi.preimage hf⟩

theorem core_of_exhaustion_product (f : M → ℝ) (hf : Continuous f)
    (hsub : ∀ b : ℝ, IsCompact (f ⁻¹' Iic b)) (a : ℝ)
    {Y : Type*} [TopologicalSpace Y]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (e : upperEnd f hf a ≃ₜ Y × Ioi a)
    (he : ∀ x : upperEnd f hf a, (e x).2.val=f x.val) :
    HasFiniteCore c hc A := by
  let b := a+1
  have hab : a<b := by dsimp [b]; linarith
  let B : Opens M := ⟨f ⁻¹' Iio b,isOpen_Iio.preimage hf⟩
  let S := {t : Ioi a | t.val<b}
  let : ContractibleSpace (Ioi a) := (convex_Ioi a).contractibleSpace ⟨b,hab⟩
  let : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (exists_between hab)
  let : ContractibleSpace S := (raySliceEquiv a b).contractibleSpace
  apply core_of_collar c hc A F e B S _ _ _ (hsub b) (fun _ hx ↦ le_of_lt hx)
  · intro x
    change f x.val<b ↔ (e x).2.val<b
    rw [he]
  · apply top_unique
    intro x _
    exact (lt_or_ge a (f x)).imp_right (fun ha ↦ lt_of_le_of_lt ha hab)

end ANNS.NativeFixedIntegration
