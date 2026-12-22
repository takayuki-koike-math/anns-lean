module

public import ANNSUedaBridge.FormalTensorGenerate
public import ANNSUedaBridge.FormalTensorControlled

/-! # ANNS IV.2.19. Analytic tuples congruent to a formal relation at a prescribed order -/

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

open Tower
theorem coord_part (b : x ∈ B) {v : I → Fun R B} (e : v ∈ part (J.onOpen B) (I → Fun R B) n) :
    coord b v ∈ part (J.atPoint x) (I → LocalRing R x) n :=
  (mem_part _).mpr fun i => push_mem (OpenTower.respects J B b) ((mem_part v).mp e i)

omit [Fintype I] in
theorem coord_sub (b : x ∈ B) (v w : I → Fun R B) :
    coord b (v - w) = coord b v - coord b w :=
  funext fun i => map_sub (germAt R b) (v i) (w i)

variable {a : I → Tower.Limit (J.onOpen B)} {v w : I → Fun R B}

def Matches (a : I → Tower.Limit (J.onOpen B)) (n : ℕ) (v : I → Fun R B) : Prop :=
  ∀ i, level (J.onOpen B) n (a i) = Tower.take (J.onOpen B) n (v i)

omit [Fintype I] in
theorem Matches.lower (e : Matches a m v) (d : n ≤ m) : Matches a n v :=
  fun i => (Tower.compat (a i) d).symm.trans (congrArg (Tower.lower _ d) (e i))

theorem Matches.diff (e : Matches a n v) (t : Matches a n w) :
    v - w ∈ part (J.onOpen B) (I → Fun R B) n :=
  (mem_part _).mpr fun i => Ideal.Quotient.eq.mp ((e i).symm.trans (t i))

theorem Matches.adjust (e : Matches a n v)
    (t : v - w ∈ part (J.onOpen B) (I → Fun R B) n) : Matches a n w :=
  fun i => (e i).trans (Ideal.Quotient.eq.mpr ((mem_part _).mp t i))

omit [Fintype I] in
theorem matches_all (a : I → Tower.Limit (J.onOpen B)) :
    ∃ u : ℕ → I → Fun R B, ∀ n, Matches a n (u n) := by
  choose v t using fun i => Tower.representative (a i)
  exact ⟨fun n i => v i n,fun n i => (t i n).symm⟩

theorem formal_kernel (h : IsComplexSpace R) (hm : Coherent M)
    {s : I → Coherence.Sec M B} (z : (∑ i, OpenTower.realize J B (a i) • expand J M B (s i)) = 0)
    {w : ℕ → I → Fun R B} (e : ∀ n, Matches a n (w n))
    (b : x ∈ B) (n : ℕ) :
    coord b (w n) ∈ LinearMap.ker (equation b s) ⊔ part (J.atPoint x) (I → LocalRing R x) n := by
  let := h.noetherian x
  let := finite_stalk hm.1 x
  apply approximate_kernel _ _ (fun l => coord b (w l))
  · intro m d
    rw [← coord_sub]
    exact coord_part b (((e m).lower d).diff (e n))
  · intro l
    by_cases p : x ∈ J.support
    · rw [← zero_reduce]
      have d := read_sum s (⟨⟨x,p⟩,b⟩ : J.pre B) a (w l) (n:=l) (e l)
      rw [z,map_zero] at d
      exact d.symm
    · rw [off_part J M l p]
      exact Submodule.mem_top


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
