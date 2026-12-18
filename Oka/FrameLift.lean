module

public import Oka.FrameRelations

/-! Simultaneous lifts of admissible relations and their local generation property. -/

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

def LiftGenerators (d : B ⟶ D) (P : Columns D U J) (i : V ≤ U) (Q : Columns B V P.I) : Prop :=
  (∀ l, Closed d P i (Q.s l) (Q.m l)) ∧
    ∀ {W : Opens Y} (k : W ≤ V) x a, Closed d P (k.trans i) x a →
      ∀ q ∈ W, ∃ (T : Opens Y) (j : T ≤ W), q ∈ T ∧ ∃ c, mix Q.m (j.trans k) c = cut j a

theorem LiftGenerators.restrict (h : LiftGenerators d P i Q) (j : W ≤ V) :
    LiftGenerators d P (j.trans i)
      ⟨Q.I,Q.finite,fun l => rst B j (Q.s l),fun l => cut j (Q.m l)⟩ := by
  refine ⟨fun l => closed_cut (h.1 l) j,?_⟩
  intro Z k x a ha q hq
  obtain ⟨T,m,ht,c,hc⟩ := h.2 (k.trans j) x a ha q hq
  exact ⟨T,m,ht,c,(mix_res _ _ _ _).trans hc⟩

theorem lift_generators [Fintype J] (hr : Coherent R (SheafOfModules.unit R))
    (H : Model d e N O) (hn : Coherent R N) (u : U ≤ O) (r : Compatible e P)
    (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (Q : Columns B V P.I), p ∈ V ∧ LiftGenerators d P i Q := by
  obtain ⟨Z,k,hz,L,fL,t,ht,gen⟩ := admissible_solved hr H hn u r hp
  choose W j hw x hx using fun l => (ht l).2 p hz
  obtain ⟨V,m,hv,v⟩ := refine_all hz hw
  let Q : Columns B V P.I := ⟨L,fL,fun l => rst B (v l) (x l),fun l => cut m (t l)⟩
  refine ⟨V,m.trans k,Q,hv,fun l => ?_,?_⟩
  · change Closed d P _ (rst B (v l) (x l)) (cut m (t l))
    constructor
    · rw [action_res,hx,rst_rst,lin_cut]
    · rw [← mix_cut _ k,(ht l).1]
      funext a
      simp [cut]
  · intro W j y a ha q hq
    have hh : Admissible d P (j.trans (m.trans k)) a := by
      refine ⟨ha.2,fun s hs => ⟨W,le_rfl,hs,y,?_⟩⟩
      rw [rst_id,ha.1]
    obtain ⟨T,l,ht,c,hc⟩ := gen W (j.trans m) a hh q hq
    exact ⟨T,l,ht,c,(mix_res t m (l.trans j) c).trans (funext hc)⟩
end Oka.Grauert.Perfect
