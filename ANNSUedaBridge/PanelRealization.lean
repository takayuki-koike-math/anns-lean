module

public import ANNSUedaBridge.FamilyDescent
public import ANNSUedaBridge.SubordinatePanels
public import ANNSUedaBridge.AmbientScalar

/-! # ANNS IV.1.40. From closed cochains of ambient germs to holomorphic functions. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.Trace
open Functions
open scoped Panels Functions
namespace Panels
namespace Ambient
variable {J : Type} {U : J → Opens X}
    (a : OrderedCech.Comparison.A (holomorphic X).sheaf U 1)

def transition (i j : J) : (holomorphic X).group (U i ⊓ U j) :=
  edge (holomorphic X).sheaf.obj U a i j inf_le_left inf_le_right

theorem transition_add (ha : d (holomorphic X).sheaf U 1 a = 0) (i j k : J) (p : X)
    (hi : p ∈ U i) (hj : p ∈ U j) (hk : p ∈ U k) :
    (transition a i j).val ⟨p,hi,hj⟩ + (transition a j k).val ⟨p,hj,hk⟩ =
      (transition a i k).val ⟨p,hi,hk⟩ := by
    let W := U i ⊓ U j ⊓ U k
    have fi : W ≤ U i := inf_le_left.trans inf_le_left
    have fj : W ≤ U j := inf_le_left.trans inf_le_right
    have fk : W ≤ U k := inf_le_right
    have e := delta_one (holomorphic X).sheaf.obj U a i j k fi fj fk
    unfold d at ha
    rw [ha] at e
    have hz : (0 : OrderedCech.S (holomorphic X).sheaf.obj W) = _ := (map_zero _).symm.trans e
    have eq : edge (holomorphic X).sheaf.obj U a i j fi fj + edge (holomorphic X).sheaf.obj U a j k fj fk =
        edge (holomorphic X).sheaf.obj U a i k fi fk := sub_eq_zero.mp (by rw [hz]; abel)
    exact congrArg (fun f : (holomorphic X).group W => f.val ⟨p,⟨hi,hj⟩,hk⟩) eq

def realize (ha : d (holomorphic X).sheaf U 1 a = 0)
    (D : Panels C) (r : Fin D.size → J) (h : ∀ i,D.patch i ≤ U (r i)) : D.cycles := by
  refine ⟨fun i j => ofFunction _ (raw (transition a (r i) (r j)))
    ((raw_hol _).mono (inf_le_inf (h i) (h j))),?_⟩
  intro i j k x hi hj hk
  change raw (transition a (r i) (r j)) x + raw (transition a (r j) (r k)) x =
    raw (transition a (r i) (r k)) x
  rw [raw_at (transition a (r i) (r j)) (x := x) ⟨h i hi,h j hj⟩,
      raw_at (transition a (r j) (r k)) (x := x) ⟨h j hj,h k hk⟩,
      raw_at (transition a (r i) (r k)) (x := x) ⟨h i hi,h k hk⟩,← map_add]
  exact congrArg (AnalyticGerm.eval x) (transition_add a ha _ _ _ x (h i hi) (h j hj) (h k hk))

theorem realize_cycle (ha : d (holomorphic X).sheaf U 1 a = 0)
    (D : Panels C) (r : Fin D.size → J) (h : ∀ i,D.patch i ≤ U (r i))
    (i j : Fin D.size) (p : C) (hi : p.val ∈ D.patch i) (hj : p.val ∈ D.patch j) :
    (D.analytic (realize a ha D r h)).val i j p hi hj =
      (transition a (r i) (r j)).val ⟨p.val,h i hi,h j hj⟩ := by
  refine Eq.trans ?_ (raw_germ _ _)
  let W := D.patch i ⊓ D.patch j
  let b := (realize a ha D r h).val i j
  change Main.scalarPointGerm W W.isOpen (lift b.val) (regular b) p.val (show p.val ∈ W from ⟨hi,hj⟩) = _
  refine eq_raw ?_
  filter_upwards [W.isOpen.mem_nhds (show p.val ∈ W from ⟨hi,hj⟩)] with y hy
  exact value ((realize a ha D r h).val i j) hy

end Ambient
end Panels

end
end ANNS.ChapterIV.JetTopology
