module

public import ANNS.ChapterII.ScalarSignFrame

/-! # ANNS II.3.82–84. Constant Čech cochains in the actual frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.ScalarDescent

open OrderedCech.Comparison OrderedCech.TopologicalComparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {ι : Type} (U : ι → Opens M) (hU : Good U)

abbrev iso := constantToParallel (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)

def parallelCycle (n : ℕ) (z : cycles U ℂ n) :
    OrderedCech.Parallel.Z (cocycle M 1) (flat M 1) (atlas M 1 E) U n := by
  let b := Primitive.rankOne U n z.val
  let e := Primitive.constants (cocycle M 1) (flat M 1) (atlas M 1 E)
    U (transitions M 1) (Primitive.nativeGood U hU)
  refine ⟨e n b,?_⟩
  change parallelCoboundary (cocycle M 1) (flat M 1) (atlas M 1 E) U n (e n b) = 0
  dsimp only [e,b]
  rw [← Primitive.constants_d, ← Primitive.rankOne_d,
    show CechComplexCoefficients.differential (sets U) ℂ n z.val = 0
    from z.property,map_zero,map_zero]

theorem nerve_value (n : ℕ) (z : cycles U ℂ n) :
    cm U (iso E (M := M)).hom n (toSections U ℂ n z.val) =
      OrderedCech.Parallel.bundleCochains (cocycle M 1) (flat M 1) (atlas M 1 E) U n
        (parallelCycle E U hU n z).val := by
  funext t
  apply Subtype.ext
  by_cases ht : (intersection U t : Set M).Nonempty
  · let T : CechCochains.Tuple (sets U) n := ⟨t,ht⟩
    refine (constant_value (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)
      (intersection U t) (toSections U ℂ n z.val t) (z.val T) (fun _ ↦ rfl)).trans ?_
    exact (constantCochain_apply (cocycle M 1) (flat M 1) (atlas M 1 E)
      (transitions M 1) U n (Primitive.rankOne U n z.val) T).symm
  · apply BundleConnection.Primal.Open.ext (atlas M 1 E)
    exact fun x hx ↦ (ht ⟨x,hx⟩).elim

theorem constants_class (n : ℕ) (z : cycles U ℂ n) :
    Primitive.constantH E U hU n (cl _ (closed z)) =
      parallelClassOf (cocycle M 1) (flat M 1) (atlas M 1 E) U n (parallelCycle E U hU n z) := by
  let w : Integral.CechComplexCoefficients.Cohomology (sets U) ℂ n := Submodule.Quotient.mk z
  change Primitive.constantH E U hU n ((nerveEquiv hU.connected ℂ n).toAddEquiv w) = _
  rw [Primitive.constantH,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  cases n <;> rfl

theorem constants_cohomology (n : ℕ)
    (x : OrderedCech.Comparison.Hc (GX M ℂ) U n) :
    hm U (iso E (M := M)).hom n x =
      OrderedCech.Parallel.parallelEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) U n
        (Primitive.constantH E U hU n x) := by
  obtain ⟨a,rfl⟩ := (nerveEquiv hU.connected ℂ n).surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change hm U (iso E).hom n (cl _ (closed z)) =
    OrderedCech.Parallel.parallelEquiv _ _ _ U n (Primitive.constantH E U hU n (cl _ (closed z)))
  rw [cl_cm,constants_class]
  exact cl_eq_mk _ _ _ (OrderedCech.Parallel.isClosed _ _ _ U n (parallelCycle E U hU n z))
    (nerve_value E U hU n z)

end ANNS.ChapterII.LocalDeRham.ScalarDescent
