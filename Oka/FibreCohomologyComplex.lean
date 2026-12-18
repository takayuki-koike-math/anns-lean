module

public import Oka.FibreCohomologyBaseChange
public import Oka.FibreCohomologyShortExact

/-! Base change of fibre cohomology complexes, their homology, exactness and short exactness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 103000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable (S : ShortComplex (SheafOfModules.{0} X.R))
variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
variable (s : IsPullback j g f k)

attribute [local instance] Projection.pull_additive

include h m l n p c in
theorem rebase_complex_iso (q : ℕ) (z : Z) :
    IsIso (S.mapNatTrans (changeFibre s q z)) :=
  @ShortComplex.isIso_of_isIso _ _ _ _ _ (S.mapNatTrans (changeFibre s q z))
    (changeFibre_iso s q z h m) (changeFibre_iso s q z l n) (changeFibre_iso s q z p c)

def rebaseComplex (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
    (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃) (q : ℕ) (z : Z) :
    S.map (functor f q (k.base z)) ≅ (S.map (pull j)).map (functor g q z) :=
  let _ := rebase_complex_iso S h m l n p c s q z
  asIso (S.mapNatTrans (changeFibre s q z))

include h m l n p c s

theorem homology_pull (z : Z) :
    homologyDimension g (S.map (pull j)) z = homologyDimension f S (k.base z) := by
  funext q
  exact (ShortComplex.homologyMapIso (rebaseComplex S s h m l n p c q z)).symm.toLinearEquiv.finrank_eq

theorem exact_pull (q : ℕ) (z : Z) :
    ((S.map (pull j)).map (functor g q z)).Exact ↔ (S.map (functor f q (k.base z))).Exact :=
  ShortComplex.exact_iff_of_iso (rebaseComplex S s h m l n p c q z).symm

theorem short_pull (q : ℕ) (z : Z) :
    ((S.map (pull j)).map (functor g q z)).ShortExact ↔
      (S.map (functor f q (k.base z))).ShortExact :=
  ShortComplex.shortExact_iff_of_iso (rebaseComplex S s h m l n p c q z).symm
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
