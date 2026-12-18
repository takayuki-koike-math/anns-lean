module

public import Oka.AnalyticSpacePatchReduction
public import Oka.RingedChartPresentation

/-! The product sheaf is a locally nilpotent thickening, and the chart arrows preserve its complex scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

def thick (X Z : AnalyticSpace) : Thickening (sheaf X Z) (functions X Z) where
  π := π X Z
  comm := fun a b => comm a b
  onto := by
    intro P a p hp
    have u := reductionChart p
    obtain ⟨x,h⟩ := chart_mem p
    exact h ▸ u.onto a (show (chart p).base x ∈ P from h.symm ▸ hp)
  finite p := by
    obtain ⟨x,h⟩ := chart_mem p
    exact h ▸ (reductionChart p).finite x
  nil p := by
    obtain ⟨x,h⟩ := chart_mem p
    exact h ▸ (reductionChart p).nil x

def chartLift (i : X × Z) : Layers.Lift (chart i).source.T (thick X Z) (hol (chart i)) :=
  ⟨arrow i,(reductionChart i).square⟩

def constant (X Z : AnalyticSpace) (z : ℂ) : Pieces (⊤ : Opens (X × Z)) :=
  fun i => (chart i).source.scalars z

theorem constant_match (X Z : AnalyticSpace) (z : ℂ) : Match (constant X Z z) := by
  intro i j T f g _ t _ _
  exact (f.scalar t z).trans (g.scalar t z).symm

def constants (X Z : AnalyticSpace) (z : ℂ) : Coeff (sheaf X Z) ⊤ :=
  assemble (constant_match X Z z)

theorem view_const (i : X × Z) (z : ℂ) :
    view i ⊤ (constants X Z z) = (chart i).source.scalars z :=
  assemble_view (constant_match X Z z) i

def scalars (X Z : AnalyticSpace) : ℂ →+* Coeff (sheaf X Z) ⊤ where
  toFun := constants X Z
  map_zero' := ext_views fun i => (view_const i _).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := ext_views fun i => (view_const i _).trans ((map_one _).trans (map_one _).symm)
  map_add' z w := by
    apply ext_views
    intro i
    rw [view_const,map_add,map_add,view_const,view_const]
  map_mul' z w := by
    apply ext_views
    intro i
    rw [view_const,map_mul,map_mul,view_const,view_const]

theorem linear (i : X × Z) : Preserves (chartLift i) (chart i).source.scalars (scalars X Z) :=
  (preserves_iff _).mpr (view_const i)

theorem presented (X Z : AnalyticSpace) :
    Presented (thick X Z) (scalars X Z) := by
  intro p
  obtain ⟨x,h⟩ := chart_mem p
  exact h ▸ Ringed.OpenChart.presentedAt (u := chartLift p) (openChart p)
    ((chart p).source.presented x) (linear p)
end ProductPatch
end Oka.Grauert.AnalyticSpace
