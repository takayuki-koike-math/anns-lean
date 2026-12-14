module

public import ANNS.ChapterI.ComponentCohomology
public import ANNS.ChapterI.TwoComponents

/-! # I.8.56. Mayer–Vietoris for separating neighborhoods -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

open scoped ContDiff Manifold
set_option synthInstance.maxHeartbeats 400000
namespace ANNS.Hypersurface

open NativeIdentityCanonical NativeOpenFlat

variable (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]


/-- Vanishing of the first Betti number, even without finite type. -/
def FirstBettiZero (X : Type*) [TopologicalSpace X] : Prop :=
  Module.rank ℂ (AlgebraicTopology.SingularCohomology X ℂ 1)=0

include E in
/-- A connected neighborhood with precisely two sides suffices. -/
theorem separation [ConnectedSpace M] (U V : Opens M) (huv : U ⊔ V=⊤)
    (hv : IsConnected (V : Set M)) (ht : Nat.card (ConnectedComponents ↥(U ⊓ V))=2) :
    (IsConnected (U : Set M) ∨ Nat.card (ConnectedComponents U)=2) ∧
    (FirstBettiZero M → Nat.card (ConnectedComponents U)=2) := by
  have ht' : IsConnected ((U ⊔ V : Opens M) : Set M) := by rw [huv]; exact isConnected_univ
  obtain ⟨fP,hP⟩ := one_dimensional E ht'
  obtain ⟨fB,hB⟩ := one_dimensional E hv
  let : Finite (ConnectedComponents ↥(U ⊓ V)) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨fC,hC⟩ := component_number E (U ⊓ V)
  let c := cocycle M 1
  let hc := flat M 1
  let A := atlas M 1 E
  obtain ⟨fA,hle,heq⟩ := separation_rank (diagonalOnQuotients c hc A U V 0)
    (differenceOnQuotients c hc A U V 0) (connectingOnQuotients c hc A U V 0)
    (diagonal_zero_injective c hc A U V) (exact_quotients_at_pair c hc A U V 0)
    (exact_quotients_at_intersection c hc A U V 0) (hP.trans hB.symm)
  let : Finite (ConnectedComponents U) := finite_components E U
  have hA := (component_number E U).2
  have hb : Nat.card (ConnectedComponents U) ≤ 2 := hA.symm.le.trans
    (hle.trans (hC.trans ht).le)
  constructor
  · have hp : 0 < Nat.card (ConnectedComponents U) := by
      obtain ⟨x,y,hxy,_⟩ := Nat.card_eq_two_iff.mp ht
      obtain ⟨z,_⟩ := ConnectedComponents.surjective_coe x
      let : Nonempty (ConnectedComponents U) := ⟨ConnectedComponents.mk (⟨z.val,z.property.1⟩ : U)⟩
      exact Nat.card_pos
    exact (show Nat.card (ConnectedComponents U)=1 ∨ Nat.card (ConnectedComponents U)=2 by
      omega).imp_left connected_of_one
  · intro h
    have hz : Subsingleton (H E (U ⊔ V) (0+1)) := by
      rw [huv]
      let : Subsingleton (AlgebraicTopology.SingularCohomology M ℂ 1) := rank_zero_iff.mp h
      exact (globalOrdinary E (M := M) 1).injective.subsingleton
    exact hA.symm.trans ((heq hz).trans (hC.trans ht))

end ANNS.Hypersurface
