module

public import ANNSUedaBridge.FormalTensorGenerators
public import ANNSUedaBridge.FormalTensorLift

/-! # ANNS IV.2.19. Dividing an analytic section of a power with prescribed generators -/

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

open scoped Pointwise

theorem span_vals {s : I → Coherence.Sec M B} (g : Spans M s) (b : x ∈ B) :
    Submodule.span (LocalRing R x) (Set.range (vals b s)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr ((spans s).mp g x b z)

theorem span_sections (h : IsComplexSpace R)
    (u : SteinOpen (ThickModel.functions h) B) (hm : Coherent M)
    {s : I → Coherence.Sec M B} (g : Spans M s) (t : Coherence.Sec M B) :
    t ∈ Submodule.span (Fun R B) (Set.range s) := by
  obtain ⟨a,e⟩ := OpenTower.solve h u hm g t
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,e⟩

theorem power_sections (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : SteinOpen (ThickModel.functions h) B) (hm : Coherent M)
    (e : Framed J B) {s : I → Coherence.Sec M B} (g : Spans M s)
    (t : Coherence.Sec M B)
    (a : ∀ x (b : x ∈ B), atGerm M b t ∈ part (J.atPoint x) (At M x) n) :
    t ∈ J.onOpen B ^ (n+1) • Submodule.span (Fun R B) (Set.range s) := by
  obtain ⟨r,f,w,l⟩ := e.powers n
  let y (z : Fin r × I) : Coherence.Sec M B := f z.1 • s z.2
  have k : Constraint.Generates (Powers.condition J M n) y := by
    intro x b
    rw [Powers.condition,part,w x b,← span_vals g b,Powers.products]
    apply congrArg (Submodule.span _)
    apply congrArg Set.range
    funext z
    exact (atGerm_smul b (f z.1) (s z.2)).symm
  obtain ⟨c,d⟩ := OpenTower.solve h u (Powers.coherent h hj hm n) k.lift
    (Constraint.sectionOf (Powers.condition J M n) t a)
  apply Submodule.smul_mono_left l
  rw [Powers.products]
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨c,?_⟩
  have v := congrArg ((Powers.inc J M n).val.app (op B)).hom d
  simp only [map_sum,map_smul] at v
  exact v

theorem lift_coefficients (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : SteinOpen (ThickModel.functions h) B) (hm : Coherent M)
    (e : Framed J B) {s : I → Coherence.Sec M B} (g : Spans M s)
    (t : ℕ → Coherence.Sec M B) (d : Cauchy J M t) :
    ∃ (a : I → Tower.Limit (J.onOpen B)) (c : ℕ → I → Fun R B),
      (∀ n i, Tower.level (J.onOpen B) n (a i) = Tower.take (J.onOpen B) n (c n i)) ∧
      ∀ n, (∑ i, c n i • s i) = t n :=
  lift_span _ s t (span_sections h u hm g _) (fun n => power_sections h hj u hm e g _ (d n))


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
