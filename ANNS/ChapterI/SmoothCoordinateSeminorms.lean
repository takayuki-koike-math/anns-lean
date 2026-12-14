module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionTopology

/-! # Coordinate seminorms for ANNS I.6.41

Evaluating the iterated derivative on all words in a finite real basis gives
an equivalent family of compact seminorms. Constants depend only on the
basis and derivative order, never on the function or compact set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology NNReal
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- All coordinate words of an m-linear form, in the given real basis. -/
def coefficients (m : ℕ) : (E [×m]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin m → ι) → ℂ) where
  toFun A α := A (fun i ↦ b (α i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem coefficients_injective (m : ℕ) : Injective (coefficients b m) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ ↦ b)
  exact fun α ↦ congrFun h α

include b in
/-- Finite dimensionality of the actual space of continuous multilinear forms. -/
theorem finiteDimensional_jet (m : ℕ) : FiniteDimensional ℂ (E [×m]→L[ℝ] ℂ) :=
  FiniteDimensional.of_injective (coefficients b m) (coefficients_injective b m)

def coefficientsCLM (m : ℕ) : (E [×m]→L[ℝ] ℂ) →L[ℂ] ((Fin m → ι) → ℂ) := by
  let := finiteDimensional_jet b m
  exact ⟨coefficients b m, (coefficients b m).continuous_of_finiteDimensional⟩

theorem norm_le_coefficients (m : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ A, ‖A‖ ≤ C * ‖coefficients b m A‖ := by
  let := finiteDimensional_jet b m
  obtain ⟨C, hC, h⟩ := (coefficients b m).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (coefficients_injective b m))
  exact ⟨C, hC, ZeroHomClass.bound_of_antilipschitz (coefficients b m) h⟩

/-- Coordinate words of the derivative, as an actual continuous function on K_j. -/
def coordinateJet {U : Set E} (hU : IsOpen U) (K : CompactCover U) (j m : ℕ) :
    Functions U →ₗ[ℂ] C(K.sets j, (Fin m → ι) → ℂ) where
  toFun f := ⟨fun x ↦ coefficients b m (jetLinearMap hU K j m f x),
    (coefficientsCLM b m).continuous.comp (jetLinearMap hU K j m f).continuous⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    change coefficients b m (jetLinearMap hU K j m (f + g) x) = _
    simp only [map_add, ContinuousMap.add_apply]
    rfl
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    change coefficients b m (jetLinearMap hU K j m (c • f) x) = _
    simp only [map_smul, ContinuousMap.smul_apply]
    rfl

def coordinateSeminorm {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (i : ℕ × ℕ) : Seminorm ℂ (Functions U) :=
  (normSeminorm ℂ C(K.sets i.1, (Fin i.2 → ι) → ℂ)).comp (coordinateJet b hU K i.1 i.2)

theorem coordinateSeminorm_le {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (i : ℕ × ℕ) (f : Functions U) :
    coordinateSeminorm b hU K i f ≤ ‖coefficientsCLM b i.2‖ * seminorm hU K i f := by
  change ‖coordinateJet b hU K i.1 i.2 f‖ ≤
    ‖coefficientsCLM b i.2‖ * ‖jetLinearMap hU K i.1 i.2 f‖
  refine (ContinuousMap.norm_le _ (show 0 ≤
    ‖coefficientsCLM b i.2‖ * ‖jetLinearMap hU K i.1 i.2 f‖ by positivity)).mpr ?_
  intro x
  exact ((coefficientsCLM b i.2).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((jetLinearMap hU K i.1 i.2 f).norm_coe_le_norm x)
      (norm_nonneg _))

theorem seminorm_le_coordinateSeminorm (m : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {U : Set E} (hU : IsOpen U) (K : CompactCover U)
      (j : ℕ) (f : Functions U),
      seminorm hU K (j, m) f ≤ C * coordinateSeminorm b hU K (j, m) f := by
  obtain ⟨C, hC, hb⟩ := norm_le_coefficients b m
  refine ⟨C, hC, fun hU K j f ↦ ?_⟩
  change ‖jetLinearMap hU K j m f‖ ≤ C * ‖coordinateJet b hU K j m f‖
  apply (ContinuousMap.norm_le _ (mul_nonneg C.coe_nonneg (norm_nonneg _))).mpr
  intro x
  exact (hb _).trans (mul_le_mul_of_nonneg_left
    ((coordinateJet b hU K j m f).norm_coe_le_norm x) C.coe_nonneg)

/-- Coordinate-word seminorms give precisely the previously constructed topology. -/
theorem withCoordinateSeminorms {U : Set E} (hU : IsOpen U) (K : CompactCover U) :
    WithSeminorms (show (ℕ × ℕ) → Seminorm ℂ (Space hU K) from
      coordinateSeminorm b hU K) := by
  classical
  apply (withSeminorms hU K).congr
  · intro i
    refine ⟨{i}, ‖coefficientsCLM b i.2‖₊, ?_⟩
    intro f
    change coordinateSeminorm b hU K i f ≤
      ‖coefficientsCLM b i.2‖ * (({i} : Finset (ℕ × ℕ)).sup (seminorm hU K)) f
    rw [Finset.sup_singleton]
    exact coordinateSeminorm_le b hU K i f
  · intro i
    obtain ⟨C, _, h⟩ := seminorm_le_coordinateSeminorm b i.2
    refine ⟨{i}, C, ?_⟩
    intro f
    change seminorm hU K i f ≤
      C * (({i} : Finset (ℕ × ℕ)).sup (coordinateSeminorm b hU K)) f
    rw [Finset.sup_singleton]
    exact h hU K i.1 f

/-- The maximum of all coordinate-word seminorms of order at most the given order. -/
def upToCoordinateSeminorm {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (i : ℕ × ℕ) : Seminorm ℂ (Functions U) :=
  (Finset.range (i.2 + 1)).sup (fun m ↦ coordinateSeminorm b hU K (i.1, m))

/-- Including all lower orders in each seminorm preserves the topology. -/
theorem withUpToCoordinateSeminorms {U : Set E} (hU : IsOpen U) (K : CompactCover U) :
    WithSeminorms (show (ℕ × ℕ) → Seminorm ℂ (Space hU K) from
      upToCoordinateSeminorm b hU K) := by
  classical
  apply (withCoordinateSeminorms b hU K).congr
  · intro i
    refine ⟨(Finset.range (i.2 + 1)).image (fun m ↦ (i.1, m)), 1, ?_⟩
    simp only [one_smul, Finset.sup_image]
    exact le_rfl
  · intro i
    refine ⟨{i}, 1, ?_⟩
    simp only [one_smul, Finset.sup_singleton]
    exact Finset.le_sup (f := fun m ↦ coordinateSeminorm b hU K (i.1, m))
      (Finset.mem_range.mpr (Nat.lt_succ_self i.2))

end ANNS.SmoothFunctions
