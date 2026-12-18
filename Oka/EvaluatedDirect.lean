module

public import Oka.EvaluatedThick
public import Oka.SteinFactorSheaf

/-! Evaluations on the actual direct image for a quotient with holomorphically constant fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x y : X}
variable {U W : Opens X} {V D : Opens Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {E : Thickening S B}
variable {σ : S ⟶ direct R f} {g : Grauert.Map A B f}
variable {Z : Type} [TopologicalSpace Z] {H : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {b : Evaluated H}
variable (T) (d : SteinFactor.Descent A f)

def image : Evaluated (direct R f) where
  ev x := (d.model.ev x).comp (T.map (pre f _))
  res := by
    intro P Q i x s
    change d.model.ev x (T.map _ (ρ R (pre_le f i) s)) = _
    rw [T.map_res]
    exact d.model.res i x (T.map _ s)
  continuous s := d.model.cont (T.map _ s)

theorem image_ev (x : pre f V) (s : Coeff R (pre f V)) :
    (image T d).ev ⟨f x,x.property⟩ s = (ofThick T).ev x s :=
  d.apply x (T.map _ s)

theorem image_values : Values (ofThick T) (image T d) (𝟙 (direct R f)) :=
  fun _ _ x => (image_ev T d x _).symm

theorem descended {u : H ⟶ direct R (f ≫ k)} (h : Values (ofThick T) b u) :
    Values (f := k) (image T d) b u := by
  intro V s y
  obtain ⟨x,hx⟩ := d.quotient.surjective y.val
  obtain ⟨y,hy⟩ := y
  change f x = y at hx
  subst y
  exact (image_ev T d (V := pre k V) ⟨x,hy⟩ _).trans (h V s ⟨x,hy⟩)
end Oka.Grauert.Evaluated
