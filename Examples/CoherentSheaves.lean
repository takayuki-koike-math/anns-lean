import ANNS.ChapterIII.CoherentSheaves

open ANNS.ChapterIII ANNS.ChapterIII.Coherence TopologicalSpace CategoryTheory
open CategoryTheory.Limits
variable {n : ℕ} (Ω : Opens (Fin n → ℂ)) (V : Opens Ω)

-- The user of Oka I can work directly with ordinary functions.
example (f : Fin 3 → (Fin n → ℂ) → ℂ) (h : ∀ i, DifferentiableOn ℂ (f i) Ω) (x : Ω) :
    Holomorphic.RelationFamily (D := Ω) f
      (fun i ↦ Oka.Cauchy.analyticOnNhd_of_differentiableOn Ω.isOpen (h i)) x :=
  theorem_1_41_functions Ω f h x

-- Both degenerate matrix sizes occur in the formal statement.
example (A : Matrix (Fin 0) (Fin 3) (Coeff (holomorphicSheaf Ω) V)) :
    Coherent ((Slice.realize (holomorphicSheaf Ω) V).obj (kernel (matrixMap (holomorphicSheaf Ω) A))) :=
  lemma_1_40_coherent (theorem_1_41 n Ω) A

example (A : Matrix (Fin 2) (Fin 0) (Coeff (holomorphicSheaf Ω) V)) :
    LocallyFinitelyGenerated
      ((Slice.realize (holomorphicSheaf Ω) V).obj (kernel (matrixMap (holomorphicSheaf Ω) A))) :=
  analyticMatrixKernel Ω A

-- A single bound holds on all subopens. No assumption on J 0.
example (J : ℕ → analyticIdeal Ω)
    (hJ : ∀ i ≥ 1, LocallyFinitelyGenerated (J i).toSheafOfModules)
    (h : MonotoneOn J (Set.Ici 1)) {K : Set Ω} (hk : IsCompact K) :
    ∃ (U : Opens Ω) (i : ℕ), K ⊆ U ∧ 1 ≤ i ∧ ∀ j ≥ i, AgreeOn (J j) (J i) U :=
  theorem_1_44_ideal J (fun i hi ↦ proposition_1_43_ideal Ω (J i) (hJ i hi)) h hk

example : Coherent (generatedIdeal Ω ∅).toSheafOfModules :=
  (corollary_1_45 (Ω := Ω) ∅).1

example : ¬ LocallyFinitelyGenerated (Vanishing.vanish Vanishing.plane Vanishing.disk) :=
  example_1_38.2.2.2.2.1
