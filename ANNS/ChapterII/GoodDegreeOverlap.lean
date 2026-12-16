module

public import ANNS.ChapterII.GoodDegreePotential

/-! # ANNS II.3.85. Potentials for arbitrary corresponding cocycle representatives -/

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

open ANNS.AlgebraicTopology unitInterval

def restrictSmall (U : ι → Opens X) (c : SingularCycles X G) : SmallCycles U G :=
  ⟨ANNS.Integral.SimplicialCochains.pullback G (cover X (sets U)).ι 1 c.val,by
    change ANNS.Integral.SimplicialCochains.differential (cover X (sets U) : SSet) G 1
      (ANNS.Integral.SimplicialCochains.pullback G (cover X (sets U)).ι 1 c.val) = 0
    rw [← ANNS.Integral.SimplicialCochains.pullback_differential,
      show ANNS.Integral.SimplicialCochains.differential (singular X) G 1 c.val = 0 from c.property,map_zero]⟩

theorem comparison_small (hu : iSup U = ⊤) (h : Good U) (c : SingularCycles X G) :
    singularToCech hu h G 1 (singularClass c) =
    toCech U G 1 (ANNS.Integral.SmallSingular.goodCoverCechEquiv X (sets U) G h 1
      (SmallClass (U := U) (G := G) (restrictSmall U c))) := by
  let e := ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1
  change toCech U G 1 (ANNS.Integral.SmallSingular.goodCoverCechEquiv X (sets U) G h 1
    (ANNS.Integral.SimplicialCochains.cohomologyPullback G (cover X (sets U)).ι 1
      (e.symm (e (Submodule.Quotient.mk c))))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The point-functions here are singular zero-cochains. They need not be
continuous. Their chart differences are the original locally constant sections. -/
theorem potentials (hu : iSup U = ⊤) (h : Good U) (a : A (GX X G) U 1)
    (ha : d (GX X G) U 1 a = 0) (c : SingularCycles X G)
    (e : singularToCech hu h G 1 (singularClass c) = cl a ha) :
    ∃ v : ι → X → G,
      (∀ i j x, x ∈ U i → x ∈ U j → v j x - v i x = entry a i j x) ∧
      (∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
        c.val (pathSimplex p) = v i x - v i y) := by
  obtain ⟨z,rfl⟩ := toSections_surjective h.connected G 1 a
  have hz : ANNS.Integral.CechComplexCoefficients.differential (sets U) G 1 z = 0 :=
    (toSections_injective U G 2) ((toSections_d z).trans (ha.trans (map_zero _).symm))
  let a : NerveCycles U G := ⟨z,hz⟩
  rw [comparison_small] at e
  have ee : ANNS.Integral.SmallSingular.goodCoverCechEquiv X (sets U) G h 1
      (SmallClass (U := U) (G := G) (restrictSmall U c)) = NerveClass (U := U) (G := G) a :=
    toCech_injective h.connected G 1 e
  obtain ⟨b,hb,hb'⟩ := primitive h a (restrictSmall U c) ee
  refine ⟨atVertex b,?_,fun i _ _ p ↦ path_difference b c hb' i p⟩
  intro i j x hi hj
  refine (chart_difference b a hb i j x hi hj).trans ?_
  exact (entry_eq (toSections U G 1 z) ![i,j]
    ⟨x,by intro k; fin_cases k; exact hi; exact hj⟩).symm

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
