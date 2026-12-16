module

public import ANNS.ChapterII.GoodDegreeComparison

/-! # ANNS II.3.85. Recovering the signs of the two edges of the total complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

abbrev complexes (U : ι → Opens X) := inSubset X ∘ sets U

abbrev NerveCycles (U : ι → Opens X) (G : Type u) [AddCommGroup G] :=
  ANNS.Integral.NonnegativeCohomology.cycles (ANNS.Integral.CechComplexCoefficients.differential (sets U) G) 1

abbrev SmallCycles (U : ι → Opens X) (G : Type u) [AddCommGroup G] :=
  ANNS.Integral.NonnegativeCohomology.cycles (ANNS.Integral.SimplicialCochains.differential (cover X (sets U) : SSet) G) 1

abbrev SmallClass (c : SmallCycles U G) :
    ANNS.Integral.SimplicialCochains.Cohomology (cover X (sets U) : SSet) G 1 :=
  Submodule.Quotient.mk c

abbrev NerveClass (a : NerveCycles U G) :
    ANNS.Integral.CechComplexCoefficients.Cohomology (sets U) G 1 := Submodule.Quotient.mk a

/-- If representatives match under the *actual* isomorphism of I.7.24,
a single degree-zero cochain simultaneously accounts for both signs. -/
theorem primitive (h : Good U) (a : NerveCycles U G) (c : SmallCycles U G)
    (e : ANNS.Integral.SmallSingular.goodCoverCechEquiv X (sets U) G h 1 (SmallClass (U := U) (G := G) c) = NerveClass (U := U) (G := G) a) :
    ∃ b : ANNS.Integral.CechSimplicial.Cochain (complexes U) G 0 0,
      ANNS.Integral.CechSimplicial.coboundary (complexes U) G 0 0 b = ANNS.Integral.SmallSingular.constantCochain X (sets U) G 1 a.val ∧
      ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 b =
        - ANNS.Integral.CechSimplicial.augmentation (complexes U) G 1 c.val := by
  have ht := ANNS.Integral.SmallSingular.goodCoverCechEquiv_via_total X (sets U) G h 1 (SmallClass (U := U) (G := G) c)
  rw [e] at ht
  let M := fun p q ↦ ANNS.Integral.CechSimplicial.Cochain (complexes U) G q p
  let N := fun p q ↦ ANNS.Integral.CechSimplicial.Cochain (complexes U) G p q
  let K := ANNS.Integral.CechSimplicial.signedDiagram (complexes U) G
  obtain ⟨b,hb⟩ := (Submodule.Quotient.eq (p := (K.total.boundary K.d_square 1).range)).mp ht
  have he := congrArg Subtype.val hb
  have h₁ := congrFun (congrFun he 1) 0
  have h₂ := congrFun (congrFun he 0) 1
  let A := ANNS.Integral.SmallSingular.constantCochain X (sets U) G 1 a.val
  let C := ANNS.Integral.CechSimplicial.augmentation (complexes U) G 1 c.val
  change ANNS.Integral.CechSimplicial.coboundary (complexes U) G 0 0 (b.val 0 0) + 0 =
    ANNS.Integral.FirstQuadrant.single M 1 0 A 1 0 - ANNS.Integral.FirstQuadrant.single N 1 0 C 0 1 at h₁
  change 0 + (-1 : ℤ)^0 • ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 (b.val 0 0) =
    ANNS.Integral.FirstQuadrant.single M 1 0 A 0 1 - ANNS.Integral.FirstQuadrant.single N 1 0 C 1 0 at h₂
  rw [add_zero,ANNS.Integral.FirstQuadrant.single_same,ANNS.Integral.FirstQuadrant.single_left _ (by decide),sub_zero] at h₁
  rw [zero_add ((-1 : ℤ)^0 • ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 (b.val 0 0)),pow_zero,one_smul,ANNS.Integral.FirstQuadrant.single_same,
    ANNS.Integral.FirstQuadrant.single_left _ (by decide),zero_sub] at h₂
  exact ⟨b.val 0 0,h₁,h₂⟩

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
