module

public import ANNSUedaBridge.FormalTensorMatrix

/-! # ANNS IV.2.19. Uniform analytic relations in the commutative stalk coordinates of IV.2.19 -/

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

abbrev vals (b : x ∈ B) (s : I → Coherence.Sec M B) (i : I) := atGerm M b (s i)

abbrev equation (b : x ∈ B) (s : I → Coherence.Sec M B) :=
  linMap (A := LocalRing R x) (vals b s)

theorem atGerm_sum (b : x ∈ B) (s : I → Coherence.Sec M B) (a : I → Fun R B) :
    atGerm M b (∑ i, a i • s i) = equation b s (coord b a) := by
  rw [map_sum, equation,linear_apply]
  exact Finset.sum_congr rfl fun i _ => atGerm_smul b (a i) (s i)

theorem atGerm_sum_cut (i : A ≤ B) (b : x ∈ A) (s : I → Coherence.Sec M B)
    (a : I → Fun R A) :
    atGerm M b (∑ j, a j • Coherence.cut M i (s j)) = equation (i b) s (coord b a) := by
  rw [atGerm_sum,equation,equation,linear_apply,linear_apply]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun t : At M x => coord b a j • t) (atGerm_cut i b (s j))

/-- III.1.36 supplies one finite list of analytic relations that works on
a whole neighborhood, including for a row not generating its codomain. -/
theorem relations (m : Coherent M) (s : I → Coherence.Sec M B) (b : x ∈ B) :
    ∃ (A : Opens R.space) (i : A ≤ B), x ∈ A ∧ ∃ (K : Type) (_ : Fintype K)
      (r : K → I → Fun R A), ∀ y (v : y ∈ A),
      LinearMap.ker (equation (i v) s) =
        Submodule.span (LocalRing R y) (Set.range (cols v r)) := by
  obtain ⟨A,i,a,K,inst,r,eq,gen⟩ := m.uniform s x b
  refine ⟨A,i,a,K,inst,r,fun y v => le_antisymm ?_ ?_⟩
  · intro z hz
    have e : (∑ j, forgetStalk R y (z j) • germ M (i v) (s j)) = 0 := by
      refine Eq.trans ?_ (show equation (i v) s z = 0 from hz)
      exact Finset.sum_congr rfl fun j _ =>
        (scalar (z j) (atGerm M (i v) (s j))).symm
    obtain ⟨c,w⟩ := gen y v _ e
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨fun k => (forgetStalk R y).symm (c k),?_⟩
    funext j
    apply (forgetStalk R y).injective
    rw [Finset.sum_apply,map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (w j)
    change forgetStalk R y ((forgetStalk R y).symm (c k) * germAt R v (r k j)) = _
    rw [map_mul,RingEquiv.apply_symm_apply]
    exact congrArg (c k * ·) (forgetStalk_germ v (r k j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (atGerm_sum_cut i v s (r k)).symm.trans
      ((congrArg (atGerm M v) (eq k)).trans (map_zero _))

end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
