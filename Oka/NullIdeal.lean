module

public import Oka.NullStein
public import Oka.AtlasIdeal
public import Oka.LocalAnalyticSets

/-! The ideal sheaf of the set of zeros in a thickening. Sections vanish after reduction on the specified set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable {Z : Set Y} {I : Type} [Fintype I]

theorem eval_res (j : W ≤ V) (x : W) (s : Coeff S V) :
    B.ev x (D.map W (ρ S j s)) = B.ev ⟨x.val,j x.property⟩ (D.map V s) :=
  (congrArg (B.ev x) (D.map_res j s)).trans (B.res j x (D.map V s))

def vanishing (Z : Set Y) : (SheafOfModules.unit S).Submodule where
  obj U := {
    carrier := {s | B.vanishes Z (D.map U.unop s)}
    zero_mem' := fun y _ => map_zero ((B.ev y).comp (D.map U.unop))
    add_mem' := by
      intro s t hs ht y hy
      exact (map_add ((B.ev y).comp (D.map U.unop)) s t).trans
        ((congrArg₂ (· + ·) (hs y hy) (ht y hy)).trans (add_zero _))
    smul_mem' := by
      intro a s hs y hy
      exact (map_mul ((B.ev y).comp (D.map U.unop)) a s).trans
        ((congrArg (B.ev y (D.map _ a) * ·) (hs y hy)).trans (mul_zero _)) }
  map := by
    intro V W j s hs x hx
    exact (eval_res D j.unop.le x s).trans (hs _ hx)
  isSheaf := by
    intro V s hs x hx
    obtain ⟨W,i,h,hxW⟩ := hs x x.property
    exact (eval_res D i.le ⟨x,hxW⟩ s).symm.trans (h ⟨x,hxW⟩ hx)

abbrev sheaf (Z : Set Y) := (vanishing D Z).toSheafOfModules

theorem analytic (f : J → Coeff S ⊤) : AnalyticSubset B (zeroSet D f) :=
  analytic_iff_equations.mpr fun _ =>
    ⟨⊤,trivial,J,inferInstance,fun j => D.map ⊤ (f j),fun _ => Iff.rfl⟩

theorem eval (t : Sec (sheaf D Z) U) : B.vanishes Z (D.map U t.val) := t.property

theorem obtain_reduced (t : Sec (sheaf D Z) U) :
    ∃ a : Sec (B.vanishingIdeal Z) U, a.val = D.map U t.val :=
  ⟨⟨_,eval D t⟩,rfl⟩
end Oka.Grauert.Nullstellensatz
