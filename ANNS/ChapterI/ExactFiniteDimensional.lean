module

public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite dimensionality from the middle of an exact sequence

No surjectivity at the right endpoint is required: restrict that map to
its actual range, then use mathlib's finite-generation theorem.
-/

@[expose] public section

namespace ANNS.ExactFiniteDimensional

variable {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z]

theorem of_exact (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) (he : f.range=g.ker)
    [FiniteDimensional K X] [FiniteDimensional K Z] : FiniteDimensional K Y := by
  apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict)
  · apply LinearMap.exact_iff.mpr
    rw [LinearMap.ker_rangeRestrict,he]
  · exact g.surjective_rangeRestrict

theorem finrank_le (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) (he : f.range=g.ker)
    [FiniteDimensional K X] [FiniteDimensional K Z] :
    Module.finrank K Y ≤ Module.finrank K X+Module.finrank K Z := by
  let : FiniteDimensional K Y := of_exact f g he
  have hdim := g.finrank_range_add_finrank_ker
  have hf := f.finrank_range_le
  have hg := Submodule.finrank_le g.range
  rw [he] at hf
  omega

end ANNS.ExactFiniteDimensional
