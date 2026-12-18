module

public import Oka.TopDegreeThickBeta
public import Oka.TopDegreeSpecialization
public import Oka.AnalyticJetLength

/-! A canonical jet quotient for the cohomology of the actual thickened fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

def thickDimension (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) (n : ℕ) : ℕ :=
  Module.finrank ℂ ↥(thickGroup f M q y n)

open AnalyticDimension
variable {y : Y}
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
include h m b

theorem thick_kernel (n : ℕ) :
    (thickBeta f M q y n).ker = LocalRank.powers Y.T Y.scalars ((image f q).obj M) y (n+1) := by
  ext x
  exact (thick_data h m b n).2 x

def jetEquiv (n : ℕ) :
    LocalRank.jet Y.T Y.scalars ((image f q).obj M) y (n+1) ≃ₗ[ℂ]
      ↥(thickGroup f M q y n) :=
  (Submodule.quotEquivOfEq _ _ (thick_kernel h m b n).symm).trans
    ((thickBeta f M q y n).quotKerEquivOfSurjective (thick_data h m b n).1)

theorem thick_length (n : ℕ) :
    thickDimension f M q y n = LocalRank.lengthAt Y.T Y.scalars ((image f q).obj M) y (n+1) :=
  (jetEquiv h m b n).symm.finrank_eq

theorem thick_finite (n : ℕ) : FiniteDimensional ℂ ↥(thickGroup f M q y n) := by
  let _ := LocalRank.jet_finite Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant)
    (on_support f h m q).1 (n+1)
  exact Module.Finite.equiv (jetEquiv h m b n)

theorem thick_first : thickDimension f M q y 0 = Cohomology.dimension f M q y := by
  rw [thick_length h m b,rank h m b]
  rfl
end Oka.Grauert.AnalyticSpace.TopDegree
