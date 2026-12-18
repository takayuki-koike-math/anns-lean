module

public import Oka.FibreCohomologyBaseChange
public import Oka.SquareFlatLiftNatural

/-! Canonical comparison on the full subcategory of coherent sheaves with proper support, natural in the coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}

def naturalIso (s : IsPullback j g f k) (q : ℕ) (z : Z) :
    (BaseSquare.supported X.R f.base).ι ⋙ functor f q (k.base z) ≅
      (BaseSquare.supported X.R f.base).ι ⋙ pull j ⋙ functor g q z :=
  NatIso.ofComponents
    (fun M => let _ := changeFibre_iso s q z M.property.1 M.property.2
              asIso ((changeFibre s q z).app M.obj))
    (fun u => (changeFibre s q z).naturality ((BaseSquare.supported X.R f.base).ι.map u))

def rebaseIso (s : IsPullback j g f k) (h : ProperSupport f.base M) (m : Coherent X.R M)
    (q : ℕ) (z : Z) : ↥(group f M q (k.base z)) ≃ₗ[ℂ] ↥(group g ((pull j).obj M) q z) :=
  LinearEquiv.ofBijective (rebase s q z M) (rebase_bijective s q z h m)

theorem rebaseIso_natural (s : IsPullback j g f k) (u : M ⟶ N)
    (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N) (q : ℕ) (z : Z)
    (x : ↥(group f M q (k.base z))) :
    rebaseIso s l n q z (atFibre f u q (k.base z) x) =
      atFibre g ((pull j).map u) q z (rebaseIso s h m q z x) :=
  rebase_natural s q z u x
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
