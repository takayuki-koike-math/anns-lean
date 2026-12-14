module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ANNS.ChapterI.HilbertSeries

/-! # Homogeneous subquotients for the Hilbert--Serre induction

Taking a homogeneous submodule or quotient preserves an internal decomposition.
Finite-dimensionality of the individual pieces is preserved as well.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

open DirectSum

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]
variable (ℳ : ι → Submodule K M) [Decomposition ℳ]
variable (N : Submodule K M) (hN : N.IsHomogeneous ℳ)

/-- The degree pieces of a submodule, formed by intersection. -/
def submoduleDegree (i : ι) : Submodule K N := (ℳ i).comap N.subtype

/-- The degree pieces of a quotient, formed by image. -/
def quotientDegree (i : ι) : Submodule K (M ⧸ N) := (ℳ i).map N.mkQ

include hN in
/-- A homogeneous submodule inherits the internal direct-sum decomposition. -/
theorem submodule_isInternal : IsInternal (submoduleDegree ℳ N) := by
  classical
  apply isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 i hi
    apply Subtype.ext
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero ℳ).mp
      (Decomposition.isInternal ℳ).submodule_iSupIndep s (fun j => (v j : M)) hv
      (by simpa using congrArg N.subtype hv0) i hi
  · apply top_unique
    intro x _
    let v (i : ι) : N := ⟨decompose ℳ x.val i, hN i x.property⟩
    have he : ∑ i ∈ (decompose ℳ x.val).support, v i = x := by
      apply Subtype.ext
      simpa [v] using sum_support_decompose ℳ x.val
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mem_iSup_of_mem i (show v i ∈ submoduleDegree ℳ N i from
      (decompose ℳ x.val i).property)

include hN in
/-- A homogeneous quotient inherits the internal direct-sum decomposition. -/
theorem quotient_isInternal : IsInternal (quotientDegree ℳ N) := by
  classical
  apply isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0
    have hex : ∀ i ∈ s, ∃ x : M, x ∈ ℳ i ∧ N.mkQ x = v i := fun i hi => hv i hi
    choose u hu hu' using hex
    let w (i : ι) : M := if hi : i ∈ s then u i hi else 0
    have hw (i : ι) (hi : i ∈ s) : w i ∈ ℳ i := by simpa [w, hi] using hu i hi
    have hw' (i : ι) (hi : i ∈ s) : N.mkQ (w i) = v i := by
      simpa [w, hi] using hu' i hi
    have hs : ∑ i ∈ s, w i ∈ N := by
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change N.mkQ (∑ i ∈ s, w i) = 0
      simpa only [map_sum, Finset.sum_congr rfl hw'] using hv0
    intro i hi
    have hproj : (decompose ℳ (∑ j ∈ s, w j) i : M) = w i := by
      rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_eq_single i]
      · exact decompose_of_mem_same ℳ (hw i hi)
      · intro j hj hji
        exact decompose_of_mem_ne ℳ (hw j hj) hji
      · exact fun hn => (hn hi).elim
    have hwi : w i ∈ N := hproj ▸ hN i hs
    rw [← hw' i hi]
    exact (Submodule.Quotient.mk_eq_zero N).mpr hwi
  · apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    rw [← sum_support_decompose ℳ y, map_sum]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem
      (f := N.mkQ) (decompose ℳ y i).property)

omit [DecidableEq ι] [Decomposition ℳ] in
/-- Finiteness of every submodule component. -/
theorem submoduleDegree_finite [∀ i, Module.Finite K (ℳ i)] (i : ι) :
    Module.Finite K (submoduleDegree ℳ N i) := by
  let f : submoduleDegree ℳ N i →ₗ[K] ℳ i :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : ℳ i => z.val) h

omit [DecidableEq ι] [Decomposition ℳ] in
/-- Finiteness of every quotient component. -/
theorem quotientDegree_finite [∀ i, Module.Finite K (ℳ i)] (i : ι) :
    Module.Finite K (quotientDegree ℳ N i) := by
  let f := (N.mkQ.domRestrict (ℳ i)).rangeRestrict
  have he : (N.mkQ.domRestrict (ℳ i)).range = quotientDegree ℳ N i := by
    simp [quotientDegree]
  rw [← he]
  exact Module.Finite.of_surjective f (LinearMap.range_eq_top.mp
    (LinearMap.range_rangeRestrict _))

section NaturalDegrees

variable (𝒱 : ℕ → Submodule K M) [Decomposition 𝒱]

/-- A finite-dimensional graded space has only finitely many nonzero degrees. -/
theorem finite_degree_support [Module.Finite K M] : {n | 𝒱 n ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (Decomposition.isInternal 𝒱).submodule_iSupIndep

/-- The finite-dimensional base case of the Hilbert--Serre induction. -/
theorem finite_dimensionSeries_polynomial [Module.Finite K M] :
    ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
      dimensionSeries (fun n => Module.finrank K (𝒱 n)) := by
  obtain ⟨N, hN⟩ := (finite_degree_support 𝒱).bddAbove
  apply dimensionSeries_polynomial _ (N + 1)
  intro n hn
  apply Submodule.finrank_eq_zero.mpr
  by_contra h
  have := hN h
  omega

variable (d : ℕ) (T : M →ₗ[K] M)
variable (hT : ∀ n, ∀ x ∈ 𝒱 n, T x ∈ 𝒱 (n + d))

include hT in
/-- Projection commutes with a homogeneous map after shifting the degree. -/
theorem homogeneous_map_projection (x : M) (n : ℕ) :
    (decompose 𝒱 (T x) (n + d) : M) = T (decompose 𝒱 x n) := by
  apply Decomposition.inductionOn 𝒱 (motive := fun x =>
    (decompose 𝒱 (T x) (n + d) : M) = T (decompose 𝒱 x n))
  · simp
  · intro i y
    by_cases hi : i = n
    · subst i
      rw [decompose_of_mem_same 𝒱 (hT n y y.property),
        decompose_of_mem_same 𝒱 y.property]
    · rw [decompose_of_mem_ne 𝒱 (hT i y y.property) (by omega),
        decompose_of_mem_ne 𝒱 y.property hi, map_zero]
  · intro x y hx hy
    simpa only [map_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      using congrArg₂ (· + ·) hx hy

include hT in
/-- Below the shift, the image has zero homogeneous component. -/
theorem homogeneous_map_projection_below (x : M) (n : ℕ) (hn : n < d) :
    (decompose 𝒱 (T x) n : M) = 0 := by
  apply Decomposition.inductionOn 𝒱 (motive := fun x => (decompose 𝒱 (T x) n : M) = 0)
  · simp
  · intro i y
    exact decompose_of_mem_ne 𝒱 (hT i y y.property) (by omega)
  · intro x y hx hy
    simp only [map_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hx, hy,
      add_zero]

include hT in
/-- The kernel of a homogeneous linear map is homogeneous. -/
theorem homogeneous_kernel : T.ker.IsHomogeneous 𝒱 := by
  intro n x hx
  change T (decompose 𝒱 x n) = 0
  rw [← homogeneous_map_projection 𝒱 d T hT, LinearMap.mem_ker.mp hx]
  simp

include hT in
/-- The image of a homogeneous linear map is homogeneous. -/
theorem homogeneous_range : T.range.IsHomogeneous 𝒱 := by
  rintro n x ⟨y, rfl⟩
  by_cases hn : d ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + d := ⟨n - d, (Nat.sub_add_cancel hn).symm⟩
    rw [homogeneous_map_projection 𝒱 d T hT]
    exact ⟨decompose 𝒱 y j, rfl⟩
  · rw [homogeneous_map_projection_below 𝒱 d T hT y n (by omega)]
    exact T.range.zero_mem

end NaturalDegrees

end ANNS.Hilbert

