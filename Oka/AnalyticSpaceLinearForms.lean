module

public import Oka.AnalyticSpaceRepresentUniversal
public import Oka.EvaluatedUnit
public import Oka.SplitExtensionTest

/-! The relative functor of linear forms on a module, described by maps to the direct image of the structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension


namespace LinearSpace
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}

abbrev Target (f : T ⟶ Y) := push f.lift.σ (SheafOfModules.unit T.R)

/-- A linear form on the pullback of the coefficient sheaf, written by adjunction. -/
structure Form (M : SheafOfModules.{0} Y.R) (T : AnalyticSpace) where
  over : T ⟶ Y
  map : M ⟶ Target over

abbrev Form.value (a : Form M T) (U : Opens Y) := component a.over.lift a.map U

def Form.reindex (f : S ⟶ T) (a : Form M T) : Form M S :=
  ⟨f ≫ a.over,a.map ≫ (direct a.over.lift.σ).map (Evaluated.unitMap f.lift.σ)⟩

theorem Form.reindex_value (f : S ⟶ T) (a : Form M T) (s : Sec M U) :
    (a.reindex f).value U s = pull f.lift.σ (pre a.over.base U) (a.value U s) := rfl

theorem Form.ext {a b : Form M T} (e : a.over = b.over)
    (d : ∀ (U : Opens Y) (s : Sec M U) (i : pre a.over.base U ≤ pre b.over.base U),
      a.value U s = ρ T.R i (b.value U s)) : a = b := by
  obtain ⟨f,v⟩ := a
  obtain ⟨g,w⟩ := b
  change f = g at e
  subst g
  have eq : v = w := by
    ext P s
    exact (d P.unop s le_rfl).trans (ρ_id _)
  rw [eq]

theorem Form.value_eq {a b : Form M T} (e : a = b) (s : Sec M U)
    (i : pre a.over.base U ≤ pre b.over.base U) : a.value U s = ρ T.R i (b.value U s) := by
  subst b
  exact (ρ_id _).symm

theorem Form.injective (f : T ⟶ Y) : Function.Injective (Form.mk (M := M) f) := by
  intro v w e
  ext P s
  exact (value_eq e (U := P.unop) s le_rfl).trans (ρ_id _)

def problem (M : SheafOfModules.{0} Y.R) : Problem Y where
  Obj := Form M
  pull := Form.reindex
  id _ := Form.ext (Category.id_comp _) fun _ _ _ => (ρ_id _).symm
  comp _ _ _ := Form.ext (Category.assoc _ _ _) fun _ _ _ => (ρ_id _).symm
  proj := Form.over
  natural _ _ := rfl

theorem Form.germ_eq {a b : Form M T} (h : a = b) (s : Sec M U)
    (x : T) (p : a.over.base x ∈ U) (q : b.over.base x ∈ U) :
    germ T.R (show x ∈ pre a.over.base U from p) (a.value U s) =
      germ T.R (show x ∈ pre b.over.base U from q) (b.value U s) := by
  subst b
  rfl
end LinearSpace
end Oka.Grauert.AnalyticSpace
