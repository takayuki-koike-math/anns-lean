module

public import Oka.AnalyticSpaceImmersion
public import Oka.ClosedQuotientAnalyticFactor
public import Oka.IdealFamilyPull

/-! Closed analytic subspaces with their full quotient structure, as objects and morphisms of analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

/-- A system of stalk ideals cut out locally by finitely many sections. -/
structure ClosedIdeal (Y : AnalyticSpace) where
  ideal : IdealFamily.Ideals Y.R
  finite : IdealFamily.Local ideal

namespace ClosedIdeal
variable (F : ClosedIdeal Y)

abbrev locus := IdealFamily.zeros F.ideal

def space : AnalyticSpace :=
  let _ := ClosedQuotient.locally_compact Y.T F.ideal Y.atlas F.finite
  { carrier := F.locus
    A := Y.A.induced F.locus
    atlas := ClosedQuotient.atlas Y.T F.ideal Y.atlas F.finite
    R := ClosedQuotient.sheaf Y.T F.ideal F.locus
    T := ClosedQuotient.thick Y.T F.ideal Y.atlas F.finite
    scalars := ClosedQuotient.constants Y.T F.ideal Y.scalars F.locus
    presented := AnalyticChart.quotient Y.T F.ideal Y.atlas F.finite Y.presented
    coherent := ClosedQuotient.coherent Y.T F.ideal Y.scalars Y.atlas F.finite Y.coherent }

def inclusion : F.space ⟶ Y :=
  ⟨Restriction.inclusion F.locus,_,ClosedQuotient.inclusionLift Y.T F.ideal Y.atlas F.finite,
    AnalyticChart.inclusion Y.T F.ideal Y.atlas F.finite Y.scalars⟩

theorem immersion : ClosedImmersion F.inclusion where
  closed := ClosedQuotient.closed_embedding Y.T F.ideal Y.atlas F.finite
  onto := ClosedQuotient.pull_surjective Y.T F.ideal Y.atlas F.finite

instance mono : Mono F.inclusion := F.immersion.mono

theorem kernel (t : F.space) :
    RingHom.ker (F.inclusion.stalkMap t) = F.ideal (F.inclusion.base t) :=
  ClosedQuotient.pull_kernel Y.T F.ideal Y.atlas F.finite t

abbrev inverse (f : X ⟶ Y) : ClosedIdeal X :=
  ⟨IdealFamily.pulled f.lift F.ideal,F.finite.pulled f.lift⟩

theorem inverse_locus (f : X ⟶ Y) : (F.inverse f).locus = f.base ⁻¹' F.locus :=
  IdealFamily.zeros_pulled f.lift F.ideal X.atlas Y.atlas

def Killed (f : X ⟶ Y) : Prop := ∀ x, F.ideal (f.base x) ≤ RingHom.ker (f.stalkMap x)

theorem killed : F.Killed F.inclusion := fun t => (F.kernel t).ge

theorem lands (f : X ⟶ Y) (h : F.Killed f) (x : X) : f.base x ∈ F.locus :=
  ClosedQuotient.lands Y.T F.ideal f.lift h x

theorem Killed.comp {f : X ⟶ Y} (h : F.Killed f) (g : W ⟶ X) : F.Killed (g ≫ f) := by
  intro w r hr
  exact (comp_stalk g f w r).trans
    ((congrArg (g.stalkMap w) (show f.stalkMap _ r = 0 from h _ hr)).trans (map_zero _))
end ClosedIdeal
end Oka.Grauert.AnalyticSpace
