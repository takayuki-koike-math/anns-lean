module

public import Oka.ResidueRankPoint
public import Oka.ResidueRankPasting
public import Oka.ResidueRankSequences
public import Oka.GenericCohomologyBounds

/-! Numerical defects of specialization and their evaluation by a comparison sheaf on a new base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

def defects (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (q : ℕ) :=
  corank (Cohomology.pointMap f M q y) star

def ranks (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (q : ℕ) :=
  Module.finrank ℂ (LinearMap.range (Cohomology.beta f M q y))

def kernels (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (q : ℕ) :=
  Module.finrank ℂ (LinearMap.ker (Cohomology.beta f M q y))

theorem quotient (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (q : ℕ) :
    Module.finrank ℂ (↥(Cohomology.group f M q y) ⧸ LinearMap.range (Cohomology.beta f M q y)) =
      defects f M y q :=
  transport_corank star (Cohomology.pointMap f M q y)
    (residueEquiv (pointIn y) star _) (Cohomology.point _ _ _ _)

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem balance (y : Y) (q : ℕ) :
    defects f M y q + ranks f M y q = Cohomology.dimension f M q y := by
  rw [← quotient]
  let _ := Cohomology.fibre_finite f M q y h m
  exact Submodule.finrank_quotient_add_finrank _

theorem nullity (y : Y) (q : ℕ) :
    ranks f M y q + kernels f M y q = sizes f M y q := by
  let _ := LocalRank.finite Y.T Y.scalars _ y Y.atlas (RingHom.ext (reduce_constant Y))
    (on_support f h m q).1
  exact LinearMap.finrank_range_add_finrank_ker (Cohomology.beta f M q y)

theorem from_comparison (s : IsPullback j g f k) {z : Z}
    (t : z ∉ Cohomology.Generic.exceptional g ((pull j).obj M)) (q : ℕ) :
    defects f M (k.base z) q = corank (change s q M) z := by
  let d := FibreProduct.canonical g (pointIn z)
  have := Cohomology.Generic.base_change (proper_module s h) (coherent_pull j m)
    d (fun _ => t) q
  have e : pointIn z ≫ k = pointIn (X := Y) (k.base z) := point_unique _
  calc
    _ = corank (comparison f (pointIn z ≫ k) q M) star := by rw [e]; rfl
    _ = _ := (canonical (d.paste_horiz s) h m q star).symm.trans (horizontal s d q M star)
end Oka.Grauert.AnalyticSpace.ResidueRank
