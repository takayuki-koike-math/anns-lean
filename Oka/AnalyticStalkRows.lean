module

public import Oka.AnalyticStalkLocal
public import Oka.FiniteStalkRows

/-! A finite expansion lemma for ideals of a stalk. The analytic row theorem gives Noetherianity on a Stein chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


theorem fg_of_sum {R : Type} [Ring R] (J : Ideal R) {I : Type} [Fintype I]
    (a : I → R) (ha : ∀ i, a i ∈ J)
    (hs : ∀ x ∈ J, ∃ b : I → R, (∑ i, b i * a i) = x) : J.FG := by
  have e : Ideal.span (range a) = J := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact ha i
    · intro x h
      obtain ⟨b,rfl⟩ := hs x h
      exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_range_self i))
  rw [← e]
  exact Submodule.fg_span (finite_range a)

theorem chart_noetherian (b : IsStein B) (p : Y) : IsNoetherianRing (stalk B.R p) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro J
  obtain ⟨I,fI,s,O,hO,hs⟩ := b.coordinates p
  let P (V : Opens Y) (_ : V ≤ ⊤) (a : Row B.R Unit V) := ∀ hv : p ∈ V, germ B.R hv (a ()) ∈ J
  have hc {V : Opens Y} (i : V ≤ ⊤) (a : Row B.R Unit V) (ha : P V i a)
      {W : Opens Y} (j : W ≤ V) : P W (j.trans i) (cut j a) := by
    intro hw
    rw [cut,restrict]
    exact ha _
  obtain ⟨U,_,hu,L,fL,G,hG,hg⟩ :=
    finite_rows b.calculus (hs.repr _ hO) P hc (show p ∈ (⊤ : Opens Y) from trivial)
  refine fg_of_sum J (fun l => germ B.R hu (G l ())) (fun l => hG l hu) ?_
  intro x hx
  obtain ⟨W,j,hw,a,rfl⟩ := repr x hu
  obtain ⟨V,k,hv,d,hd⟩ := hg W j hw (fun _ => a) (fun _ => hx)
  have e := congrArg (germ B.R hv) (congrFun hd ())
  simp only [mix,cut,map_sum,map_mul,restrict] at e
  exact ⟨fun l => germ B.R hv (d l),e⟩
end Oka.Grauert.StalkRing
