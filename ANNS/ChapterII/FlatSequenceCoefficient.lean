module

public import ANNS.ChapterII.FlatSequenceExactness

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Injective and surjective coefficient maps, detected fiber by fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open TopCat.Presheaf
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

variable {J L B C : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M C}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))

/-- The Abelian coefficient morphism over the identity of one manifold. -/
def coefficient : Parallel.sheaf c hc A ⟶ Parallel.sheaf d hd D :=
  underlying hc hd A D (arrow (f := 𝟙 M) P hc hd A D)

theorem coefficient_value {U : Opens M} (z : Parallel.sectionGroup c hc A U)
    {x : M} (hx : x ∈ U) :
    value hd D U x ((coefficient P hc hd A D).hom.app (op U) z) = P.val x (value hc A U x z) := by
  have e := component_arrow (f := 𝟙 M) P hc hd A D U z
  exact (congrArg (value hd D U x) e).trans
    (transport_value (f := 𝟙 M) P hc hd A D z (y := x) hx)

theorem coefficient_stalk (x : M) (z : stalkGroup hc A x) :
    stalkValue hd D x (onStalk (coefficient P hc hd A D) x z) =
      P.val x (stalkValue hc A x z) := by
  obtain ⟨U,hu,a,rfl⟩ := exists_germ_eq (Parallel.sheaf c hc A).obj z
  unfold onStalk
  rw [stalkFunctor_map_germ_apply,stalkValue_germ,stalkValue_germ]
  exact coefficient_value P hc hd A D a hu

theorem coefficient_mono : Mono (coefficient P hc hd A D) ↔ ∀ x, Function.Injective (P.val x) := by
  rw [mono_stalk_iff]
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h a b he
    obtain ⟨z,rfl⟩ := (stalkValue hc A x).surjective a
    obtain ⟨w,rfl⟩ := (stalkValue hc A x).surjective b
    rw [← coefficient_stalk P hc hd A D,← coefficient_stalk P hc hd A D] at he
    exact congrArg _ (h ((stalkValue hd D x).injective he))
  · intro h a b he
    have e := congrArg (stalkValue hd D x) he
    rw [coefficient_stalk,coefficient_stalk] at e
    exact (stalkValue hc A x).injective (h e)

theorem coefficient_epi : Epi (coefficient P hc hd A D) ↔ ∀ x, Function.Surjective (P.val x) := by
  rw [epi_stalk_iff]
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h a
    obtain ⟨z,rfl⟩ := (stalkValue hd D x).surjective a
    obtain ⟨w,rfl⟩ := h z
    exact ⟨_,(coefficient_stalk P hc hd A D x w).symm⟩
  · intro h a
    obtain ⟨z,hz⟩ := h (stalkValue hd D x a)
    obtain ⟨w,rfl⟩ := (stalkValue hc A x).surjective z
    exact ⟨w,(stalkValue hd D x).injective ((coefficient_stalk P hc hd A D x w).trans hz)⟩

end ANNS.ChapterII.LocalDeRham.LinearPull
