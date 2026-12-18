module

public import Oka.GlobalZerosParameter

/-! Prescribing exact local orders of a holomorphic function on a Stein curve with a global coordinate, along any closed discrete set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (t : Curve.Coordinate B) (H : IsStein B) (d : Remmert.Isolated E)

include H d

theorem prescribe (m : E → ℕ) :
    ∃ f : B.Global, ∀ y : E, ∃ u : stalk B.R y.val,
      StalkRing.eval (unthick B) y.val u = 1 ∧
      global B.R y.val f = parameter t y.val ^ m y * u := by
  obtain ⟨f,hf⟩ := interpolate (unthick B) t.atlas t.atlas.scalars d
    (fun y => m y + 1) H H.structure_coherent (fun y => parameter t y.val ^ m y)
  exact ⟨f,fun y => leading t _ _ (hf y)⟩

omit [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] H d in
theorem written (p : Y) (k : ℕ) (f : B.Global)
    (u : stalk B.R p) (hu : StalkRing.eval (unthick B) p u = 1)
    (h : global B.R p f = parameter t p ^ k * u) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t.t p) ∧ g (t.t p) = 1 ∧
      ∀ᶠ y in 𝓝 p, B.val f y = (t.t y - t.t p) ^ k * g (t.t y) := by
  obtain ⟨U,i,hp,a,rfl⟩ := StalkRing.repr u (show p ∈ (⊤ : Opens Y) from trivial)
  rw [eval_germ] at hu
  change B.ev ⟨p,hp⟩ a = 1 at hu
  obtain ⟨g,hg,he⟩ := t.model.localRep p U hp a
  have eq : germ B.R hp (ρ B.R i f) = germ B.R hp (ρ B.R i (t.parameter p) ^ k * a) := by
    rw [map_mul,map_pow,StalkRing.restrict,StalkRing.restrict]
    exact h
  obtain ⟨V,hv,l,j,hv'⟩ := common eq
  refine ⟨g,hg,(he.self_of_nhds hp).symm.trans hu,?_⟩
  filter_upwards [V.isOpen.mem_nhds hv,he] with y hy e
  have r := congrArg (B.ev (⟨y,hy⟩ : V)) hv'
  simp only [B.res,map_mul,map_pow] at r
  rw [← t.value,← e (j hy)]
  exact r
end Oka.Grauert.GlobalZeros
