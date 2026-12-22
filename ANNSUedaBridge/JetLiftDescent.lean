module

public import ANNSUedaBridge.JetLiftCover
public import ANNSUedaBridge.FormalPullLocal

/-! # ANNS IV.8.3. A global frame on the original charts from a congruence on a refinement. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K : Type} {U : J → Set X} {Ω Ψ : Set X} {m n : ℕ}
namespace Line
variable {P : Line U}

namespace LiftCover
variable (L : LiftCover U C K)

def descend (h : L.Glues P n) : P.JetSection C n := by
  have hv (i : J) : (localPredicate (E := ℂ × ℂ) C n).pred (L.data P n i) := by
    apply Infinitesimal.of_local (U := P.patches C i)
    intro p
    let k := L.pick p.val
    have ho := (P.isOpen i).inter (L.isOpen k)
    have hs : U i ∩ L.V k ⊆ U i ∩ U (L.ι k) :=
      inter_subset_inter Subset.rfl (L.sub k)
    have hf := ((P.hol i (L.ι k)).mono hs).mul ((L.hol k).mono inter_subset_right)
    refine ⟨_,ho,_,hf,?_⟩
    have he : Continuous (fun q : P.patches C i => (q.val : X)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    filter_upwards [he.continuousAt.eventually
      (ho.mem_nhds (show (p.val : X) ∈ _ from ⟨p.property,L.picked p.val⟩))] with q hq
    exact ⟨hq,(L.representation h i q k hq.2).symm⟩
  refine ⟨fun i => ⟨_,hv i⟩,?_⟩
  intro i j p hi hj
  change L.data P n i ⟨p,hi⟩ = _ * L.data P n j ⟨p,hj⟩
  unfold data
  rw [← map_mul,← mul_assoc,P.coefficient_law i j (L.ι (L.pick p)) _
    ⟨⟨hi,hj⟩,L.sub _ (L.picked p)⟩]

theorem trivial (h : L.Glues P n) : P.JetTrivial C n := by
  refine ⟨L.descend h,fun i => jet_unit _ (fun p => ?_)⟩
  let k := L.pick p.val
  have e : IsUnit (P.coefficient i (L.ι k) (p.val : X) ⟨p.property,L.sub k (L.picked p.val)⟩) :=
    (unitGerm _ ((P.isOpen i).inter (P.isOpen (L.ι k))) _ (P.hol i (L.ι k)) (P.ne i (L.ι k)) _
      ⟨p.property,L.sub k (L.picked p.val)⟩).isUnit
  exact (((e.mul (L.entry_unit _ _ (L.picked p.val))).map
    (Ideal.Quotient.mk _)).map (pointValue C n p.val)).ne_zero

end LiftCover
end Line

end
end ANNS.ChapterIV.SmoothCurve
