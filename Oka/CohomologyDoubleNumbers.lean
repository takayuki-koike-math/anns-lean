module

public import Oka.CohomologyDoubleRows

/-! A rank formula and one stratification for the dimensions of iterated homology in all tridegrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

def sizes (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d)
    (y : Y) (p : τ) (r : ι) (q : ℕ) :=
  Module.finrank ℂ ↥((vector f A r q y).homology p)

theorem balance_linear (S : ShortComplex (ModuleCat.{0} ℂ)) [FiniteDimensional ℂ ↥S.X₂] :
    Module.finrank ℂ ↥S.homology + Block.dimImage S.f + Block.dimImage S.g =
      Module.finrank ℂ ↥S.X₂ := by
  rw [Block.dimImage,Block.dimImage,moduleCat_balance,add_comm]
  exact LinearMap.finrank_range_add_finrank_ker S.g.hom

variable (t : ProperFamily f A.X)
include t

theorem balance (y : Y) (p : τ) (r : ι) (q : ℕ) :
    sizes f A y p r q + ranks f (A.d (d.prev p) p) y r q +
      ranks f (A.d p (d.next p)) y r q = profile f (A.X p) y r q := by
  let _ : FiniteDimensional ℂ ↥((vector f A r q y).sc p).X₂ :=
    (t.term p).finite_homology y r q
  rw [profile_eq]
  exact balance_linear ((vector f A r q y).sc p)

theorem stratified : Stratified Y (sizes f A) := by
  have e : sizes f A = fun y p r q => profile f (A.X p) y r q -
      ranks f (A.d p (d.next p)) y r q - ranks f (A.d (d.prev p) p) y r q := by
    funext y p r q
    rw [← balance t,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [e]
  exact t.profiles.combine (adjacent t) (fun a b p r q => a p r q - b.2 p r q - b.1 p r q)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
