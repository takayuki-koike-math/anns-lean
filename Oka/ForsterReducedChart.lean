module

public import Oka.ForsterCharts
public import Oka.AnalyticSpaceCoordinatesEmbedding
public import Oka.AnalyticSpaceReduction

/-! Surjectivity on reduced stalks and local holomorphic representations in a closed chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

theorem surjective_reduction (f : X ⟶ Y) (x : X)
    (e : Function.Surjective (f.stalkMap x)) :
    Function.Surjective ((reduceMap f).stalkMap x) := by
  intro t
  obtain ⟨s,rfl⟩ := reduce_onto X.T x t
  obtain ⟨r,rfl⟩ := e s
  exact ⟨_,(reduction_natural f x r).symm⟩

theorem chart_rep (f : X ⟶ Coordinates.space I) (x : X)
    (e : Function.Surjective (f.stalkMap x)) (r : stalk X.A.R x) :
    ∃ g : (I → ℂ) → ℂ, AnalyticAt ℂ g (f.base x).val ∧
      Rep X.A r (fun y => g (f.base y).val) := by
  obtain ⟨u,hu⟩ := surjective_reduction f x e r
  obtain ⟨w,hw⟩ := AnalyticGerm.represents (A := O I) (x := f.base x) u
  obtain ⟨g,hg,l⟩ := ((Coordinates.model _).represent _).mp hw.hol
  refine ⟨g,hg,?_⟩
  change AnalyticGerm.onStalk f.hol x u = r at hu
  rw [← hu]
  exact Rep.pull f.hol (x := x) (hw.congr l)

theorem ambient_onto (j : X ⟶ OpenPart.space V) (h : ClosedImmersion j) (x : X) :
    Function.Surjective ((j ≫ OpenPart.inclusion V).stalkMap x) := by
  intro a
  obtain ⟨b,rfl⟩ := h.onto x a
  obtain ⟨c,rfl⟩ := ((OpenPart.immersion V).stalk (j.base x)).surjective b
  exact ⟨c,comp_stalk j _ x c⟩
end Oka.Grauert.Forster
