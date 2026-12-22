module

public import ANNSUedaBridge.SingularCritical

/-! # ANNS III.3.11. Only finitely many periodic points of each given period per turn. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

theorem restrict_iterates (t : ℝ) (q : ℕ) (x : ℝ) :
    (entire t)^[q] x = ((lift t)^[q] x : ℝ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    change entire t _ = (wave t ((lift t)^[q] x) : ℝ)
    simp [entire,wave]

/-- Even at the endpoints of rational tongues, the periodic points
in a fundamental interval form a finite set. -/
theorem finite_periodic (t : ℝ) (p : ℤ) (hq : 0 < q) :
    {x ∈ Icc (0:ℝ) 1 | (lift t)^[q] x = x+p}.Finite := by
  let K : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
  have hc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have h : AnalyticOnNhd ℂ (entire t)^[q] univ := fun z _ => entire_iterate t q z
  have h' : AnalyticOnNhd ℂ (fun z : ℂ => z+p) univ :=
    fun _ _ => analyticAt_id.add analyticAt_const
  have e := (h.eqOn_or_eventually_ne_of_preconnected h' isPreconnected_univ).resolve_left
    (not_translation t p hq)
  have b := hc.finite_sdiff_of_mem_codiscreteWithin
    (e.filter_mono (codiscreteWithin_mono (subset_univ K)))
  refine (b.preimage Complex.ofReal_injective.injOn).subset ?_
  intro x hx
  refine ⟨⟨x,hx.1,rfl⟩,?_⟩
  change ¬ (entire t)^[q] (x:ℂ) ≠ (x:ℂ) + p
  simp [restrict_iterates,hx.2]

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
