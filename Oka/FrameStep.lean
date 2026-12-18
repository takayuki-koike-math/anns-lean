module

public import Oka.FrameRepresent

/-! A locally generating comparison induces an algebraic comparison over every stalk in the window. -/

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
variable {C : Tower S} {P : Columns (C.X (n+1)) U J} {i : V ≤ U} {Q : Columns (C.X n) V P.I}

variable (s : LocalFrame (C.before n) (C.d n) P i Q) (hp : p ∈ V)
include s

theorem LocalFrame.chain (a : Q.I → stalk S p) :
    morph c p (C.d n) (LocalRank.combine c Q.s hp a) =
      LocalRank.combine c P.s (i hp) (matrix D Q.m hp a) ∧
    matrix D P.m (i hp) (matrix D Q.m hp a) = 0 := by
  obtain ⟨W,k,hw,b,he⟩ := Locality.represent_family a hp
  have e : row hw b = a := funext he
  have h := closed_lin s.1 k b
  rw [← e,matrix_row D Q.m k,matrix_row D P.m (k.trans i),
    LocalRank.combine_germs c Q.s k,morph_germ,
    LocalRank.combine_germs c P.s (k.trans i)]
  change ComplexStalk.germ c _ hw (action _ W (lin Q.s k b)) =
    ComplexStalk.germ c _ hw (lin P.s _ (mix Q.m k b)) ∧ _
  rw [h.1,h.2]
  exact ⟨rfl,funext fun _ => map_zero _⟩

theorem LocalFrame.step [Fintype J] :
    let _ := StalkRing.ring D p
    Step ⊥ (block (C := C) D c Q hp) (block (C := C) D c P (i hp)) := by
  let _ := StalkRing.ring D p
  refine ⟨Kills.initial _,fun a => (s.chain D c hp a).1,fun a => (s.chain D c hp a).2,?_⟩
  intro x a hx ha
  obtain ⟨W,k,hw,y,z,hz,ey,ez⟩ :=
    closed_repr D c (P := P) (d := C.d n) i hp x a hx (Inside.bottom.mp ha)
  obtain ⟨T,j,ht,b,t,e,m⟩ := s.2 k y z hz p hw
  refine ⟨row ht b,ComplexStalk.germ c _ ht t,?_,Inside.bottom.mpr (sub_eq_zero.mpr ?_)⟩
  · rw [left_eq]
    change (x : G c (C.X n) p) = morph c p (C.before n) (ComplexStalk.germ c _ ht t) +
      LocalRank.combine c Q.s hp (row ht b)
    rw [morph_germ,LocalRank.combine_germs c Q.s (j.trans k)]
    change (x : G c (C.X n) p) = ComplexStalk.germ c _ ht (action (C.before n) T t) +
      ComplexStalk.germ c _ ht (lin Q.s (j.trans k) b)
    rw [← at_add,← e,at_res,ey]
  · change a = matrix D Q.m hp (row ht b)
    rw [matrix_row D Q.m (j.trans k),← m,row_cut,ez]
end Oka.Grauert.Perfect
