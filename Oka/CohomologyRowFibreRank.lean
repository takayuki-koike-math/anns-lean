module

public import Oka.CohomologyRowSum

/-! Ranks of maps on the homology of fibre cohomology are constructible in all degrees via a single block matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {M N : SheafOfModules.{0} X.R}
variable {S T' : ShortComplex (SheafOfModules.{0} X.R)}

def inducedRank (f : X ⟶ Y) (v : S ⟶ T') (y : Y) (q : ℕ) :=
  dimImage (ShortComplex.homologyMap ((functor f q y).mapShortComplex.map v))

variable (v : S ⟶ T')
variable (h : ProperSupport f.base S.X₂) (m : Coherent X.R S.X₂)
variable (l : ProperSupport f.base S.X₃) (n : Coherent X.R S.X₃)
variable (p : ProperSupport f.base T'.X₁) (r : Coherent X.R T'.X₁)
variable (d : ProperSupport f.base T'.X₂) (e : Coherent X.R T'.X₂)

include l n d e in
theorem fibre_formula (y : Y) (q : ℕ) :
    images f (matrix v) y q =
      images f S.g y q + (inducedRank f v y q + images f T'.f y q) := by
  have := finite_sum l n d e q y
  have : FiniteDimensional ℂ ↥((functor f q y).obj T'.X₂) := fibre_finite f T'.X₂ q y d e
  exact formula (functor f q y) v

include h m l n p r d e

theorem stratified : Stratified Y (inducedRank f v) := by
  have a := images_stratified (matrix v) (proper_sum h p) (coherent_sum m r)
    (proper_sum l d) (coherent_sum n e)
  have b := (images_stratified S.g h m l n).pair (images_stratified T'.f p r d e)
  have w : inducedRank f v =
      fun y q => images f (matrix v) y q - images f S.g y q - images f T'.f y q := by
    funext y q
    rw [fibre_formula v l n d e y q,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
  rw [w]
  exact a.combine b (fun a b q => a q - b.1 q - b.2 q)
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
