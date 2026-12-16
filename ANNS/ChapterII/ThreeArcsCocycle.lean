module

public import ANNS.ChapterII.ThreeArcsPeriod

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. Every triple of edge values defines a cocycle with no further relation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext
open DegreeOne unitInterval
variable {G : Type} [AddCommGroup G]

def weight (a b c : G) : Fin 3 → Fin 3 → G :=
  ![![0,a,-c],![-a,0,b],![c,-b,0]]

theorem diagonal (a b c : G) (i : Fin 3) : weight a b c i i = 0 := by
  fin_cases i <;> rfl

theorem opposite (a b c : G) (i j : Fin 3) : weight a b c j i = -weight a b c i j := by
  fin_cases i <;> fin_cases j <;> simp [weight]

def triple (a b c : G) : Edges G :=
  fun t ↦ ⟨fun _ ↦ weight a b c (t 0) (t 1),IsLocallyConstant.const _⟩

theorem triple_closed (a b c : G) : d (GX X G) V 1 (triple a b c) = 0 := by
  funext t
  have e : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
  suffices ∀ i j k, coboundary (GX X G).obj V 1 (triple a b c) ![i,j,k] = 0 by
    rw [e]; exact this _ _ _
  intro i j k
  let T := meet V ![i,j,k]
  have hi : T ≤ V i := fun _ h ↦ h 0
  have hj : T ≤ V j := fun _ h ↦ h 1
  have hk : T ≤ V k := fun _ h ↦ h 2
  refine (res_id (GX X G).obj _).symm.trans
    ((delta_one _ V (triple a b c) i j k hi hj hk).trans ?_)
  apply Subtype.ext
  funext x
  change weight a b c j k - weight a b c i k + weight a b c i j = 0
  rcases repeat_index (hi x.property) (hj x.property) (hk x.property) with rfl|rfl|rfl
  · rw [sub_self,diagonal,add_zero]
  · rw [diagonal,opposite a b c _ _,sub_zero,neg_add_cancel]
  · rw [diagonal,zero_sub,neg_add_cancel]

theorem triple_entry (a b c : G) {i j : Fin 3} {z : X}
    (hi : z ∈ V i) (hj : z ∈ V j) :
    entry (triple a b c) i j z = weight a b c i j :=
  dite_eq_left (show z ∈ V i ⊓ V j from ⟨hi,hj⟩)

def cls (a b c : G) := cl (triple a b c) (triple_closed a b c)

theorem period_cls (a b c : G) : period G (cls a b c) = a+b+c := by
  have h₀ : circleCover (1/4) ∈ V 0 ⊓ V 1 := by
    rw [first]; exact ⟨_,⟨by norm_num,by norm_num⟩,rfl⟩
  have h₁ : circleCover (1/2) ∈ V 1 ⊓ V 2 := by
    rw [second]; exact ⟨_,⟨by norm_num,by norm_num⟩,rfl⟩
  have h₂ : (1 : Circle) ∈ V 2 ⊓ V 0 := by
    rw [third]; exact ⟨0,⟨by norm_num,by norm_num⟩,circleCover_zero⟩
  rw [cls,period_cl,totalValue,triple_entry _ _ _ h₀.1 h₀.2,triple_entry _ _ _ h₁.1 h₁.2,
    triple_entry _ _ _ h₂.1 h₂.2]
  rfl

end ANNS.ChapterII.OrderedCech.ThreeArcs
