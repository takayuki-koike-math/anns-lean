module

public import ANNSUedaBridge.FormalModuleCauchy
public import ANNSUedaBridge.FormalModuleAction

/-! # ANNS IV.2.19. Surjectivity on sections of the completion over a Stein open -/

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

theorem Represents.unique {s : ℕ → Coherence.Sec M B} {v w : Vectors J M (J.pre B)}
    (e : Represents s v) (d : Represents s w) : v = w := by
  apply sections_ext
  intro p
  apply ModuleTower.ext
  intro n
  exact (e n p.val.val p.property p.val.property).trans
    (d n p.val.val p.property p.val.property).symm

theorem Represents.map (f : M ⟶ N) {s : ℕ → Coherence.Sec M B}
    {z : Vectors J M (J.pre B)} (e : Represents s z) :
    Represents (fun i => Oka.Transfer.action f B (s i)) (onVectors J f (J.pre B) z) := by
  intro n x b p
  rw [value_eq]
  exact (map_rep (atMap f x) (e n x b p)).trans
    (congrArg (reduce (J.atPoint x) (At N x) n) (atGerm_map f b (s n)))

theorem represented (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (u : Oka.Grauert.SteinOpen (ThickModel.functions h) B)
    (z : Vectors J M (J.pre B)) : ∃ s : ℕ → Coherence.Sec M B, Represents s z := by
  choose s e using approximate h hj hm u z
  exact ⟨s,e⟩

theorem onto (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : Oka.Grauert.SteinOpen (ThickModel.functions h) B)
    (f : M ⟶ N) [Epi f] (hm : Coherent M) (hn : Coherent N) :
    Surjective (onVectors J f (J.pre B)) := by
  intro z
  obtain ⟨t,e⟩ := represented h hj hn u z
  obtain ⟨s,v,w⟩ := Cauchy.lift h hj u f hm hn e.cauchy
  obtain ⟨y,a⟩ := v.to_section
  have c := a.map f
  rw [show (fun i => Oka.Transfer.action f B (s i)) = t from funext w] at c
  exact ⟨y,c.unique e⟩

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
