module

public import Oka.HyperComparisonSequence

/-! Adjunction transposes a ladder of long sequences, including all connecting squares. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u'
variable {C : Type u} [Category.{v} C]
open ComposableArrows
variable {D : Type u'} [Category.{v'} D]
variable {F : C ⥤ D} {G : D ⥤ C} (p : F ⊣ G)
variable {S : Row C} {T : Row D}

theorem transpose {A B : C} {X Y : D}
    {a : A ⟶ B} {b : X ⟶ Y} {u : A ⟶ G.obj X} {v : B ⟶ G.obj Y}
    (h : a ≫ v = u ≫ G.map b) :
    F.map a ≫ (p.homEquiv _ _).symm v = (p.homEquiv _ _).symm u ≫ b := by
  rw [← p.homEquiv_naturality_left_symm,h,p.homEquiv_naturality_right_symm]

def Ladder.adjoint (d : Ladder S (T.map G)) : Ladder (S.map F) T where
  left n := (p.homEquiv _ _).symm (d.left n)
  middle n := (p.homEquiv _ _).symm (d.middle n)
  right n := (p.homEquiv _ _).symm (d.right n)
  fst n := transpose p (b := T.f n) (d.fst n)
  snd n := transpose p (b := T.g n) (d.snd n)
  edge n m e := transpose p (b := T.δ n m e) (d.edge n m e)
end Oka.Grauert.Hyper.Exchange
