module

public import Oka.FrameLift
public import Oka.FrameCycles

/-! Assemble lifts of relations and generators for ordinary homology into a cone comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T O : Opens Y} {p : Y} {I J L K : Type}
variable {M N A B D E : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D} {e : D ⟶ E}
variable {P : Columns D U J} {i : V ≤ U} {Q : Columns B V P.I}

def LocalFrame (b : A ⟶ B) (d : B ⟶ D) (P : Columns D U J)
    (i : V ≤ U) (Q : Columns B V P.I) : Prop :=
  (∀ l, Closed d P i (Q.s l) (Q.m l)) ∧
    ∀ {W : Opens Y} (k : W ≤ V) x a, Closed d P (k.trans i) x a →
      ∀ q ∈ W, ∃ (T : Opens Y) (j : T ≤ W), q ∈ T ∧ ∃ (c : Row R Q.I T) (y : Sec A T),
        rst B j x = action b T y + lin Q.s (j.trans k) c ∧
        cut j a = mix Q.m (j.trans k) c

def merge [Fintype I] (Q : Columns B V P.I) (g : I → Sec B V) : Columns B V P.I where
  I := Q.I ⊕ I
  finite := inferInstance
  s := Sum.elim Q.s g
  m := Sum.elim Q.m (fun _ => 0)

theorem merge_frame [Fintype I] (h : LiftGenerators d P i Q)
    {g : I → Sec B V} (hg : CycleGenerators b d g) :
    LocalFrame b d P i (merge (P := P) Q g) := by
  refine ⟨?_,?_⟩
  · rintro (l | l)
    · exact h.1 l
    · change Closed d P i (g l) 0
      exact ⟨by simp [hg.1 l,lin],mix_zero _ _⟩
  intro W k x a ha q hq
  obtain ⟨Z,j,hz,c,hc⟩ := h.2 k x a ha q hq
  have hd : action d Z (rst B j x - lin Q.s (j.trans k) c) = 0 := by
    rw [map_sub,(closed_cut ha j).1,(closed_lin h.1 (j.trans k) c).1,hc,sub_self]
  obtain ⟨T,t,ht,v,y,hy⟩ := hg.2 (j.trans k) _ hd q hz
  refine ⟨T,t.trans j,ht,Sum.elim (cut t c) v,y,?_,?_⟩
  · have hx := congrArg (· + rst B t (lin Q.s (j.trans k) c)) hy
    rw [← rst_add,sub_add_cancel,rst_rst,lin_cut] at hx
    rw [hx]
    change _ = action b T y + ∑ l : Q.I ⊕ I,
      Sum.elim (cut t c) v l • rst B ((t.trans j).trans k) (Sum.elim Q.s g l)
    rw [Fintype.sum_sum_type]
    exact (add_assoc _ _ _).trans (congrArg (action b T y + ·) (add_comm _ _))
  · rw [← cut_cut t j,← hc,mix_cut]
    funext l
    simp [merge,mix,Fintype.sum_sum_type]

theorem make_frame [Fintype J] (hr : Coherent R (SheafOfModules.unit R))
    (H : Model b d M O) (hm : Coherent R M) (G : Model d e N O) (hn : Coherent R N)
    (u : U ≤ O) (r : Compatible e P) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (Q : Columns B V P.I), p ∈ V ∧ LocalFrame b d P i Q := by
  obtain ⟨V,i,Q,hv,h⟩ := lift_generators hr G hn u r hp
  obtain ⟨W,j,hw,I,fI,g,hg⟩ := cycle_generators H hm (i.trans u) hv
  exact ⟨W,j.trans i,_,hw,merge_frame (h.restrict j) hg⟩
end Oka.Grauert.Perfect
