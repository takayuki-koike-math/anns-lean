module

public import ANNSUedaBridge.FormalTensorAnalytic

/-! # ANNS IV.2.19. A finite analytic generating row still generates after completion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

def read (p : J.pre B) (n : ℕ) :
    Vectors J M (J.pre B) →+ At M p.val.val ⧸ part (J.atPoint p.val.val) (At M p.val.val) n :=
  (trunc (J.atPoint p.val.val) (At M p.val.val) n).toAddMonoidHom.comp
    { toFun z := z.val p
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The formula for the comparison map, simultaneously at every finite level. -/
theorem read_sum (s : I → Coherence.Sec M B) (p : J.pre B)
    (a : I → Tower.Limit (J.onOpen B)) (c : I → Fun R B)
    (e : ∀ i, Tower.level (J.onOpen B) n (a i) = Tower.take (J.onOpen B) n (c i)) :
    read p n (∑ i, OpenTower.realize J B (a i) • expand J M B (s i)) =
      reduce (J.atPoint p.val.val) (At M p.val.val) n
        (equation (x:=p.val.val) p.property s (coord p.property c)) := by
  rw [map_sum,equation,linear_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact act_rep (OpenTower.evaluate_lift J B p (a i) (e i).symm)
    (z := (expand J M B (s i)).val p) rfl

theorem generate (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : SteinOpen (ThickModel.functions h) B) (hm : Coherent M)
    (e : Framed J B) {s : I → Coherence.Sec M B} (g : Spans M s)
    (z : Vectors J M (J.pre B)) :
    ∃ a : I → Model.Sec J (J.pre B), (∑ i, a i • expand J M B (s i)) = z := by
  obtain ⟨t,w⟩ := represented h hj hm u z
  obtain ⟨a,c,f,k⟩ := lift_coefficients h hj u hm e g t w.cauchy
  refine ⟨fun i => OpenTower.realize J B (a i),sections_ext ?_⟩
  intro p
  apply ModuleTower.ext
  intro n
  refine Eq.trans (read_sum s p a (c n) (f n)) ?_
  rw [← atGerm_sum,k]
  exact (w n p.val.val p.property p.val.property).symm


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
