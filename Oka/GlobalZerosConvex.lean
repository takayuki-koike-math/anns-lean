module

public import Oka.GlobalZerosDescent

/-! On a holomorphically convex reduced space all finite ideals are geometric exactly when the Remmert reduction is discrete. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f) (q : SteinFactor.FullPull A B f)

section
include q u
theorem finite_pull (h : ∀ ⦃J : Type⦄ [Fintype J] (s : J → B.Global),
    ideal s = vanishingIdeal (unthick B) s)
    {J : Type} [Fintype J] (v : J → A.Global) :
    ideal v = vanishingIdeal (unthick A) v := by
  let _ := Adic.ring (unthick A)
  refine le_antisymm (Ideal.le_radical.trans (radical_le _ _)) ?_
  intro g hg
  choose s hs using fun j => (pull_bijective u q).2 (v j)
  obtain ⟨t,rfl⟩ := (pull_bijective u q).2 g
  have ht : t ∈ vanishingIdeal (unthick B) s := by
    intro y hy
    obtain ⟨x,rfl⟩ := q.onto y
    change B.val t (f x) = 0
    rw [← pull_value u]
    apply hg x
    intro j
    change A.val (v j) x = 0
    rw [← hs,pull_value]
    exact hy j
  rw [← h] at ht
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun j => pullRing u (c j),?_⟩
  simpa only [map_sum,map_mul,hs] using congrArg (pullRing u) hc
end

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)
include H a

theorem reduction_iff :
    Principal (unthick A) ↔ DiscreteTopology (Convexity.Space A) := by
  obtain ⟨l,c,B,v,b,h,_,onto,_,i⟩ := Convexity.reduction H a
  exact (principal_descent v (SteinFactor.full_of_iso v onto)).trans (principal_iff b h)

theorem convex_ideal (h : Principal (unthick A)) {J : Type} [Fintype J] (s : J → A.Global) :
    ideal s = vanishingIdeal (unthick A) s := by
  have d := (reduction_iff H a).mp h
  obtain ⟨l,c,B,v,b,k,_,onto,_,i⟩ := Convexity.reduction H a
  exact finite_pull v (SteinFactor.full_of_iso v onto) (fun _ _ => discrete b k d) s

theorem convex_all : Principal (unthick A) ↔ AllFinite (unthick A) := by
  refine ⟨fun h => ?_,finite_implies _⟩
  let _ := Adic.ring (unthick A)
  unfold AllFinite
  dsimp only
  intro J _ s
  exact le_antisymm (radical_le _ _) ((convex_ideal H a h s).ge.trans Ideal.le_radical)

end Oka.Grauert.GlobalZeros
