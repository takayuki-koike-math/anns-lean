module

public import Oka.CurveRelationDivision

/-! A coherent sheaf on a smooth curve is free near a point exactly when its stalk has no parameter torsion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound
variable [Fintype I] {s : I → Sec N U}


theorem independent_of_injective (hm : Minimal s p)
    (hi : Function.Injective (mult c N p)) : Independent s p := by
  intro V i hv a ha
  have hs (r : I) : ∃ (W : Opens Y) (j : W ≤ V), p ∈ W ∧ ρ B.R j (a r) = 0 := by
    obtain ⟨W,j,hw,e|⟨n,d,hd,he⟩⟩ := c.factor hv (a r)
    · exact ⟨W,j,hw,e⟩
    exact False.elim (hd (relation_order c hm hi r n hw (Equation.restrict N ha j) d he))
  choose W j hw hj using hs
  obtain ⟨Z,k,hz,l⟩ := refine_all hv hw
  refine ⟨Z,k,hz,?_⟩
  funext r
  change ρ B.R k (a r) = 0
  rw [← Transfer.rr (l r) (j r),hj,map_zero]

theorem free_of_injective (h : Coherent B.R N) (hi : Function.Injective (mult c N p)) :
    FreeNear N p (size c N p) := by
  obtain ⟨U,hp,I,fi,s,hs,hm⟩ := minimal_generators c.atlas h.1 p
  obtain ⟨V,i,hv,hV⟩ := independent_near h hp (independent_of_injective c hm hi)
  refine ⟨V,hv,I,fi,shrink s i,(size_eq c hp (spans_of_generates hs p) hm).symm,?_⟩
  exact frame_of fun y hy => ⟨Spans.shrink (spans_of_generates hs y) i,
    Independent.shrink (hV y hy) i⟩

theorem injective_iff_free (h : Coherent B.R N) (p : Y) :
    Function.Injective (mult c N p) ↔ ∃ r : ℕ, FreeNear N p r :=
  ⟨fun e => ⟨_,free_of_injective c h e⟩,fun ⟨_,e⟩ => injective_of_free c e⟩

end Oka.Grauert.Curve
