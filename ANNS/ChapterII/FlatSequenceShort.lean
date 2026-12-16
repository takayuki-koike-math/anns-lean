module

public import ANNS.ChapterII.FlatSequenceCoefficient

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Fiberwise exactness is equivalent to exactness of the associated sheaves. -/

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
variable {K T : Type} [Group T] [TopologicalSpace T] {e : CousinData.Cocycle K M T}
    {t : ℕ} [DistribMulAction T (Fin t → ℂ)] [SMulCommClass T ℂ (Fin t → ℂ)]
    [ContinuousSMul T (Fin t → ℂ)]
    (Q : Rect.Hom d e id s t) (he : e.IsFlat)
    (Z : SmoothBundle.AdaptedCenters (E := E) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))

/-- Short exactness of a pair of parallel maps, stated entirely on the fibers. -/
def FiberwiseExact : Prop :=
  (∀ x, Function.Injective (P.val x)) ∧ (∀ x, Function.Exact (P.val x) (Q.val x)) ∧
    (∀ x, Function.Surjective (Q.val x))

theorem coefficient_zero (h : ∀ x, Function.Exact (P.val x) (Q.val x)) :
    coefficient P hc hd A D ≫ coefficient Q hd he D Z = 0 := by
  ext U z
  apply value_ext he Z (U := U.unop)
  intro x hx
  change value he Z U.unop x ((coefficient Q hd he D Z).hom.app U
    ((coefficient P hc hd A D).hom.app U z)) = value he Z U.unop x 0
  rw [coefficient_value _ _ _ _ _ _ hx,coefficient_value _ _ _ _ _ _ hx,map_zero]
  exact (h x).apply_apply_eq_zero _

theorem coefficient_exact_iff (w : coefficient P hc hd A D ≫ coefficient Q hd he D Z = 0) :
    (ShortComplex.mk (coefficient P hc hd A D) (coefficient Q hd he D Z) w).Exact ↔
      ∀ x, Function.Exact (P.val x) (Q.val x) := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  refine forall_congr' fun x ↦ ?_
  rw [ShortComplex.ab_exact_iff_function_exact]
  exact (transfer_exact (stalkValue hc A x) (stalkValue hd D x) (stalkValue he Z x)
    (f := onStalk (coefficient P hc hd A D) x) (g := onStalk (coefficient Q hd he D Z) x)
    (f' := P.val x) (g' := Q.val x)
    (fun z ↦ (coefficient_stalk P hc hd A D x z).symm)
    (fun z ↦ (coefficient_stalk Q hd he D Z x z).symm)).symm

theorem shortExact_iff (w : coefficient P hc hd A D ≫ coefficient Q hd he D Z = 0) :
    (ShortComplex.mk (coefficient P hc hd A D) (coefficient Q hd he D Z) w).ShortExact ↔
      FiberwiseExact P Q := by
  constructor
  · intro h
    exact ⟨(coefficient_mono P hc hd A D).mp h.mono_f,
      (coefficient_exact_iff P hc hd A D Q he Z w).mp h.exact,
      (coefficient_epi Q hd he D Z).mp h.epi_g⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ShortComplex.ShortExact.mk' ((coefficient_exact_iff P hc hd A D Q he Z w).mpr h₂)
      ((coefficient_mono P hc hd A D).mpr h₁) ((coefficient_epi Q hd he D Z).mpr h₃)

def sequence (h : FiberwiseExact P Q) : ShortComplex (AbSheaf M) :=
  ShortComplex.mk _ _ (coefficient_zero P hc hd A D Q he Z h.2.1)

theorem short_exact (h : FiberwiseExact P Q) :
    (sequence P hc hd A D Q he Z h).ShortExact :=
  (shortExact_iff P hc hd A D Q he Z _).mpr h

end ANNS.ChapterII.LocalDeRham.LinearPull
