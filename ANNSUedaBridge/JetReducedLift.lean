module

public import ANNSUedaBridge.JetReducedValue

/-! # ANNS IV.6.7. Lifting a reduced unit to compatible global units at all orders. -/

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

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

def lift (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (n : ℕ)
    (u : Space C 0) : Space C n := by
  refine ⟨fun p => Ideal.Quotient.mk _ (scalar p.val.val (reducedValue u p.val)),?_⟩
  change (localPredicate (E := ℂ × ℂ) C n).pred (U := ⊤)
    (fun p => Ideal.Quotient.mk _ (scalar p.val.val (reducedValue u p.val)))
  apply Infinitesimal.of_local (C := C) (U := ⊤)
  intro p
  refine ⟨univ,isOpen_univ,fun _ => reducedValue u p.val,
    contMDiffOn_const,?_⟩
  have he : Continuous (fun p : (⊤ : Opens C) => (p.val : X)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have e := reduced_constant hr hc u p.val
  rw [eventually_nhdsWithin_iff] at e
  filter_upwards [he.continuousAt.eventually e] with q hq
  refine ⟨trivial,?_⟩
  rw [hq q.val.property]
  rfl

theorem down_lift (h : m ≤ n) (u : Space C 0) :
    down C h (lift hr hc n u) = lift hr hc m u := by
  apply ext
  intro p
  rfl

theorem down_zero (n : ℕ) (u : Space C 0) :
    down C (Nat.zero_le n) (lift hr hc n u) = u := by
  apply ext
  intro p
  exact (reduced_germ hr hc u p).symm

theorem lift_unit (n : ℕ) {u : Space C 0} (hu : IsUnit u) :
    IsUnit (lift hr hc n u) :=
  (unit_down (Nat.zero_le n) _).mp (by rw [down_zero]; exact hu)

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
