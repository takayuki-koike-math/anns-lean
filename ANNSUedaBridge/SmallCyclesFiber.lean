module

public import ANNSUedaBridge.SmallCyclesSmooth

/-! # ANNS IV.7.4. Degree of the projection on a compact leaf. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
variable {x y : S.Surface} {b u v : ℂ}

variable {S}
namespace Periodic
variable (h : S.Periodic w)
include h

theorem cardinal : (S.cycle w).ncard = minimalPeriod S.f w := by
  have he : S.cycle w = (fun n => S.orbit n w) '' Iio (minimalPeriod S.f w) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨n,rfl⟩
    exact ⟨n % minimalPeriod S.f w,Nat.mod_lt n h.pos,iterate_mod_minimalPeriod_eq⟩
  rw [he]
  exact (Set.InjOn.ncard_image (show Set.InjOn (fun n => S.orbit n w)
    (Iio (minimalPeriod S.f w)) from iterate_injOn_Iio_minimalPeriod)).trans (ncard_Iio_nat _)

theorem fiber (hz : z ∈ S.strip) :
    S.cycleCurve w ∩ S.down ⁻¹' {S.base z} = (fun t => S.point (z,t)) '' S.cycle w := by
  ext x
  constructor
  · rintro ⟨⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩,he⟩
    have hw : (a,t) ∈ S.window := ⟨ha,h.inside ht⟩
    change S.down (S.point (a,t)) = S.base z at he
    rw [S.down_point hw] at he
    rcases S.alternatives hz ha he.symm with e|e|e
    · exact ⟨t,ht,(S.point_eq (p := (z,t)) ⟨hz,h.inside ht⟩ hw).mpr ⟨he.symm,.inl ⟨e,rfl⟩⟩⟩
    · have hf := forward (show t ∈ S.cycle w from ht)
      exact ⟨S.f t,hf,(S.point_eq (p := (z,S.f t)) ⟨hz,h.inside hf⟩ hw).mpr
        ⟨he.symm,.inr (.inl ⟨e,rfl⟩)⟩⟩
    obtain ⟨v,hv,eq⟩ := h.previous ht
    exact ⟨v,hv,(S.point_eq (p := (z,v)) ⟨hz,h.inside hv⟩ hw).mpr ⟨he.symm,.inr (.inr ⟨e,eq.symm⟩)⟩⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨⟨(z,t),⟨hz,ht⟩,rfl⟩,S.down_point (p := (z,t)) ⟨hz,h.inside ht⟩⟩

theorem inj (hz : z ∈ S.strip) : Set.InjOn (fun t => S.point (z,t)) (S.cycle w) := by
  intro u hu v hv he
  rcases ((S.point_eq (p := (z,u)) (q := (z,v)) ⟨hz,h.inside hu⟩ ⟨hz,h.inside hv⟩).mp he).2
    with e|e|e
  · exact e.2
  all_goals
    have he' : z.im = z.im + S.τ.im := e.1
    linarith [S.upper]

theorem degree (b : EllipticVariation.Torus) :
    (S.cycleCurve w ∩ S.down ⁻¹' {b}).ncard = minimalPeriod S.f w := by
  obtain ⟨z,rfl,h₁,h₂⟩ := S.fundamental b
  have hz := S.contains h₁ h₂.le
  rw [h.fiber hz,(h.inj hz).ncard_image,h.cardinal]

end Periodic
end Data

end
end ANNS.ChapterIV.Suspension
