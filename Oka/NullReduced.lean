module

public import Oka.NullChart

/-! The Nullstellensatz for a finite family of local sections, in the actual local ring of a reduced analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)

include b in
theorem reduced (hp : p ∈ U) (f : J → Coeff B.R U) (g : Coeff B.R U)
    (h : ∀ y : U, (∀ j, B.ev y (f j) = 0) → B.ev y g = 0) :
    ∃ (n : ℕ) (_ : 0 < n) (c : J → stalk B.R p),
      (germ B.R hp g)^n = ∑ j, c j * germ B.R hp (f j) := by
  obtain ⟨W,i,hw,H⟩ := b p U hp
  let x : W := ⟨p,hw⟩
  let t (a : Coeff B.R U) : (onOpen B W).Global :=
    ρ B.R (Stein.Open.up_le W) (ρ B.R i a)
  have e (a : Coeff B.R U) (y : W) :
      (onOpen B W).val (t a) y = B.ev ⟨y.val,i y.property⟩ a :=
    (B.res (Stein.Open.up_le W) ⟨y.val,(Stein.Open.up_mem W y).mpr trivial⟩
      (ρ B.R i a)).trans (B.res i y a)
  have eq (a : Coeff B.R U) : fromOpen B.R W x (global (onOpen B W).R x (t a)) =
      germ B.R hp a :=
    (fromOpen_global B.R W x _).trans (StalkRing.restrict B.R i hw a)
  obtain ⟨n,hn,c,hc⟩ := chart (B := onOpen B W) H x (t ∘ f) (t g)
    (fun y hy => (e g y).trans (h ⟨y.val,i y.property⟩ fun j => (e (f j) y).symm.trans (hy j)))
  have he := congrArg (fromOpen B.R W x) hc
  simp only [map_pow,map_sum,map_mul,Function.comp_apply,eq] at he
  exact ⟨n,hn,fun j => fromOpen B.R W x (c j),he⟩
end Oka.Grauert.Nullstellensatz
