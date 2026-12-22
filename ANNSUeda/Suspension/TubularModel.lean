module

public import ANNSUeda.Suspension.Tubular

/-! # ANNS IV.7. Pullback from the linear model without any compatibility with the leaves. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

theorem tubular_maps (h : S.Tubular) :
    ∃ (F : S.Surface → S.model.Surface) (G : S.model.Surface → S.Surface),
      Nonempty (PairMap S.center S.model.center F G) := by
  obtain ⟨F,G,hf,hg,hF,hG,he,_⟩ := h
  refine ⟨F,G,⟨{
    U := interior {x | ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F x ∧ G (F x) = x}
    V := interior {y | ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ G y}
    hU := isOpen_interior
    hV := isOpen_interior
    left := fun x hx => mem_interior_iff_mem_nhds.mpr ((hF x hx).and (he x hx))
    right := fun x hx => mem_interior_iff_mem_nhds.mpr (hG x hx)
    forward := fun _ hx => (interior_subset hx).1.contMDiffWithinAt
    backward := fun _ hx => (interior_subset hx).contMDiffWithinAt
    center := ?_
    inverse_center := ?_
    inverse := fun _ hx => (interior_subset hx).2
  }⟩⟩
  · rintro _ ⟨t,rfl⟩
    rw [hf]
    exact S.model.zero_mem t
  · rintro _ ⟨t,rfl⟩
    rw [hg]
    exact S.zero_mem t

theorem model_linear (hu : ‖S.μ‖ = 1) :
    (S.model.system (S.model_multiplier.symm ▸ hu)).Linear := by
  intro i j x hx
  have h := S.model_relation (S.model.chart_related hx.1 hx.2)
  change (S.model.chart i x).2 =
    S.model.μ ^ S.model.index (S.model.chart i x) (S.model.chart j x) * (S.model.chart j x).2
  rw [S.model_multiplier]
  exact h

theorem linearizable_of_left_inverse (hu : ‖S.μ‖ = 1)
    {F : S.Surface → S.model.Surface} {G : S.model.Surface → S.Surface}
    (H : PairMap S.center S.model.center F G) : S.germ.Linearizable :=
  (S.unitary_linearization_iff hu).mp
    (PairMap.linearizes _ S.smooth S.compact (S.order hu) (S.model_linear hu) H)

/-- IV.7.2(i) ↔ (ii), unitary multiplier, arbitrary tubular germs. -/
theorem unitary_tubular_iff (hu : ‖S.μ‖ = 1) : S.Tubular ↔ S.germ.Linearizable := by
  refine ⟨fun h => ?_,S.tubular_of_linearizable⟩
  obtain ⟨F,G,⟨a⟩⟩ := S.tubular_maps h
  exact S.linearizable_of_left_inverse hu a

end Data

end
end ANNS.ChapterIV.Suspension
