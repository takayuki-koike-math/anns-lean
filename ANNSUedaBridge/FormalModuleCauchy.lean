module

public import ANNSUedaBridge.FormalModuleApproximate
public import ANNSUedaBridge.FormalModuleCorrections
public import ANNSUedaBridge.FormalModuleAssemble

/-! # ANNS IV.2.19. Simultaneous analytic lifts, compatible at every finite order -/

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

open Oka.Transfer (action)

def Cauchy (J : DefiningIdeal R) (M : Sh R) (s : ℕ → Coherence.Sec M B) : Prop :=
  ∀ n x (b : x ∈ B), atGerm M b (s (n+1) - s n) ∈ part (J.atPoint x) (At M x) n

def Represents (s : ℕ → Coherence.Sec M B) (z : Vectors J M (J.pre B)) : Prop :=
  ∀ (n : ℕ) (x : R.space) (b : x ∈ B) (p : x ∈ J.support),
    trunc (J.atPoint x) (At M x) n (z.val ⟨⟨x,p⟩,b⟩) =
      reduce (J.atPoint x) (At M x) n (atGerm M b (s n))

theorem Represents.cauchy {s : ℕ → Coherence.Sec M B} {z : Vectors J M (J.pre B)}
    (e : Represents s z) : Cauchy J M s := by
  intro n x b
  by_cases p : x ∈ J.support
  · rw [map_sub,← eq_reduce]
    exact (ModuleTower.lower (e (n+1) x b p) (Nat.le_succ n)).symm.trans (e n x b p)
  · rw [off_part _ _ _ p]
    exact Submodule.mem_top

theorem Cauchy.to_section {s : ℕ → Coherence.Sec M B} (e : Cauchy J M s) :
    ∃ z : Vectors J M (J.pre B), Represents s z := by
  have v (p : J.pre B) := (assemble (J.atPoint p.val.val)
    (fun i => atGerm M (show p.val.val ∈ B from p.property) (s i))
    (fun i => by rw [← map_sub]; exact e _ _ _)).exists
  choose t w using v
  have u : Regular J M (U := J.pre B) t := by
    intro p n
    exact ⟨B,s n,p.property,Eventually.of_forall fun y a _ => w ⟨y,a⟩ n⟩
  exact ⟨⟨t,u⟩,fun n x b p => w ⟨⟨x,p⟩,b⟩ n⟩

theorem Cauchy.lift (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : Oka.Grauert.SteinOpen (ThickModel.functions h) B)
    (f : M ⟶ N) [Epi f] (hm : Coherent M) (hn : Coherent N)
    {t : ℕ → Coherence.Sec N B} (e : Cauchy J N t) :
    ∃ s : ℕ → Coherence.Sec M B, Cauchy J M s ∧ ∀ n, action f B (s n) = t n := by
  obtain ⟨a,d⟩ := lift_epi h u f hm hn (t 0)
  choose r k v using fun n => Powers.correct h hj u f hm hn _ (e n)
  let s : ℕ → Coherence.Sec M B := Nat.rec a (fun i z => r i + z)
  refine ⟨s,?_,?_⟩
  · intro n x b
    change atGerm M b (r n + s n - s n) ∈ _
    rw [add_sub_cancel_right]
    exact v n _ _
  · intro n
    induction n with
    | zero => exact d
    | succ n ih =>
      change action f B (r n + s n) = _
      rw [map_add,k,ih,sub_add_cancel]

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
