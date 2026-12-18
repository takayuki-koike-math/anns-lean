module

public import Oka.FrameRows
public import Oka.FrameStalk

/-! Represent a closed pair of germs by a closed pair on a common neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {A M N : SheafOfModules.{0} S} {b : A ⟶ M} {d : M ⟶ N}

variable {P : Columns N U J}

theorem closed_repr [Fintype J] (i : V ≤ U) (hp : p ∈ V)
    (x : G c M p) (a : P.I → stalk S p)
    (hx : morph c p d x = LocalRank.combine c P.s (i hp) a)
    (ha : matrix D P.m (i hp) a = 0) :
    ∃ (W : Opens Y) (k : W ≤ V) (hw : p ∈ W) (y : Sec M W) (z : Row S P.I W),
      Closed d P (k.trans i) y z ∧ ComplexStalk.germ c M hw y = x ∧ row hw z = a := by
  obtain ⟨T,j,ht,s,rfl⟩ := ComplexStalk.repr x hp
  obtain ⟨A,k,hk,t,he⟩ := Locality.represent_family a ht
  have et : row hk t = a := funext he
  rw [← et,matrix_row D P.m (k.trans (j.trans i))] at ha
  obtain ⟨Z,l,hz,hm⟩ := row_vanishes ha
  rw [mix_cut] at hm
  rw [morph_germ,← et,LocalRank.combine_germs c P.s (k.trans (j.trans i))] at hx
  obtain ⟨W,hw,u,v,e⟩ := ComplexStalk.common hx
  let r : W ⊓ Z ≤ W := inf_le_left
  let w : W ⊓ Z ≤ A := r.trans v
  have h : p ∈ W ⊓ Z := ⟨hw,hz⟩
  refine ⟨W ⊓ Z,(r.trans u).trans j,h,rst M (r.trans u) s,cut w t,
    ⟨?_,?_⟩,at_res c _ _ _,(row_cut w h t).trans et⟩
  · have e' : rst N u (action d T s) = rst N v (lin P.s (k.trans (j.trans i)) t) := e
    rw [action_res,← rst_rst _ r u,e',rst_rst,lin_cut]
  · let f : W ⊓ Z ≤ Z := inf_le_right
    rw [show w = f.trans l from rfl,← cut_cut f l,← mix_cut _ (l.trans (k.trans (j.trans i))),
      hm]
    funext a
    simp [cut]
end Oka.Grauert.Perfect
