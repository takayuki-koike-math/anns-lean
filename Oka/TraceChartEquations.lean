module

public import Oka.TraceTowerComposition
public import Oka.FormalComparisonRepresentatives

/-! A single finite list can represent a local ideal family throughout a chart and hence all its powers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {I : Type}

def Fits (W : Equations S p (P p)) : Prop :=
  (fun y : W.U => germIdeal y W.list) = inside W.U P

theorem list_equations [Fintype I] {s : I → Coeff S U} (h : Defines P s) :
    ∃ L : List (Coeff (Open.ring U S) ⊤), (fun y : U => germIdeal y L) = inside U P := by
  let v : I → Coeff (Open.ring U S) ⊤ := fun i => ρ S (Open.up_le U) (s i)
  refine ⟨Finset.univ.toList.map v,(inside_iff U).mpr ?_⟩
  intro y
  rw [germ_list,Nullstellensatz.idealAt,Nullstellensatz.generated,Ideal.map_span,
    ← range_comp,h y.val y.property,Nullstellensatz.generated]
  exact congrArg (fun w => Ideal.span (range w))
    (funext fun i => StalkRing.fromOpen_global S U y (s i))

theorem exists_chart (l : Local P) (p : Y) : ∃ W : Equations S p (P p), Fits W := by
  obtain ⟨U,hp,I,fI,s,h⟩ := l p
  obtain ⟨L,t⟩ := list_equations h
  let x : U := ⟨p,hp⟩
  have a : germIdeal x L = inside U P x := congrFun t x
  have e : Locality.generated (S := S) x L = P p := by
    rw [Locality.generated,a,inside_map]
  exact ⟨⟨U,hp,L,e⟩,t⟩
end Oka.Grauert.TraceChart
