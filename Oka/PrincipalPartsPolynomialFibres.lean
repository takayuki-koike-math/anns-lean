module

public import Oka.PrincipalPartsPolynomialOrder
public import Oka.PrincipalPartsValues

/-! Uniform polynomiality over the proper support and upper loci for degree and multiplicity on fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

theorem polynomial_over (h : ProperSupport f.base M) (m : Coherent X.R M)
    {D : Set Y} (c : IsCompact D) :
    ∃ (k : ℕ) (V : Opens Y), D ⊆ V ∧
      ∀ y ∈ V, ∀ b ∈ valuesOn f M y, ∀ n ≥ k, (poly b).eval (n : ℚ) = (b n : ℚ) := by
  obtain ⟨L,l,i⟩ := exists_compact_superset c
  obtain ⟨k,U,t,e⟩ := (relative_profile f m).polynomial (compact_over h l)
  refine ⟨k,⟨_,isOpen_interior⟩,i,?_⟩
  rintro y j _ ⟨x,⟨w,p⟩,rfl⟩
  apply e
  exact t ⟨w,show f.base x ∈ L from (show f.base x = y from p).symm ▸ interior_subset j⟩

def largeOn (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (d r : ℕ) :=
  moduleSupport M ∩ {x | toLex (d,r) ≤ degreePair (relativeLength f M x)}

theorem large_analytic (f : X ⟶ Y) (m : Coherent X.R M) (d r : ℕ) :
    AnalyticSubset X.A (largeOn f M d r) :=
  AnalyticSets.inter (support_analytic_thickening X.T X.atlas m)
    ((relative_profile f m).multiplicity_locus d r)

theorem large_jump (h : ProperSupport f.base M) (m : Coherent X.R M) (d r n : ℕ) :
    AnalyticSubset Y.A (jumpOn f (largeOn f M d r) n) :=
  jumpOn_analytic f (large_analytic f m _ _)
    (proper_subset h (large_analytic f m _ _).closed inter_subset_left) n

theorem pair_on_fibres (h : ProperSupport f.base M) (m : Coherent X.R M) (d r : ℕ) :
    AnalyticSubset Y.A {y | ∃ b ∈ valuesOn f M y, toLex (d,r) ≤ degreePair b} := by
  have e : {y | ∃ b ∈ valuesOn f M y, toLex (d,r) ≤ degreePair b} =
      f.base '' largeOn f M d r := by
    ext y
    exact ⟨fun ⟨_,⟨x,⟨t,k⟩,rfl⟩,l⟩ => ⟨x,⟨t,l⟩,k⟩,
      fun ⟨x,⟨t,l⟩,k⟩ => ⟨_,⟨x,⟨t,k⟩,rfl⟩,l⟩⟩
  rw [e]
  exact remmert_on_subset f.hol X.atlas Y.atlas (large_analytic f m _ _)
    (proper_subset h (large_analytic f m _ _).closed inter_subset_left)
end Oka.Grauert.AnalyticSpace.PrincipalParts
