module

public import Oka.TopDegreeUniversal
public import Oka.AnalyticSpaceAdicEstimate
public import Oka.AnalyticSpaceCohomologyPoint

/-! Specialization to actual cohomology on a nonreduced infinitesimal neighbourhood of a fibre. -/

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

open BaseChange
variable {n : ℕ} {y : Y}

def single (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) [Subsingleton Y] :
    G Y.scalars ((image f q).obj M) y ≃ₗ[ℂ] ↥(Cohomology.H X M q) := by
  let _ : Nonempty Y := ⟨y⟩
  let _ := Serre.sectionsModule Y.scalars ((image f q).obj M)
  let t : PointSupported y ((image f q).obj M) := fun x _ => Subsingleton.elim x y
  have r : (Transfer.pull f.lift.σ ⊤).comp Y.scalars = X.scalars := RingHom.ext f.constants
  let e : Sec ((image f q).obj M) ⊤ ≃ₗ[ℂ] ↥(Cohomology.H X M q) := by
    unfold Cohomology.H
    rw [← r]
    exact Serre.pointEquiv f.lift.σ Y.scalars M q
  exact (sectionsEquiv Y.scalars t).symm.trans e

abbrev thickGroup (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) (n : ℕ) :=
  Cohomology.H ((thickPoint y n).inverse f).space
    ((pull ((thickPoint y n).inverse f).inclusion).obj M) q

def thickTarget (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) (n : ℕ) :
    G (thickPoint y n).space.scalars ((image ((thickPoint y n).map f) q).obj
      ((pull ((thickPoint y n).inverse f).inclusion).obj M)) (centre y n) ≃ₗ[ℂ]
        ↥(thickGroup f M q y n) :=
  let _ := thick_subsingleton y n
  single ((thickPoint y n).map f) ((pull ((thickPoint y n).inverse f).inclusion).obj M) q
    (centre y n)

def thickBeta (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) (n : ℕ) :
    G Y.scalars ((image f q).obj M) y →ₗ[ℂ] ↥(thickGroup f M q y n) :=
  (thickTarget f M q y n).toLinearMap.comp (specializeThick y n q f M)
end Oka.Grauert.AnalyticSpace.TopDegree
