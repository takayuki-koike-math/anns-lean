module

public import ANNSUedaBridge.CircleBrjunoDescent

/-! # ANNS III.3.11. Homeomorphism of the unit circle with the prescribed lift. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

def point (x : ℝ) := Circle.exp (2*Real.pi*x)

theorem all_points (z : Circle) : ∃ x, point x = z := by
  obtain ⟨x,rfl⟩ := Circle.exp_surjective z
  exact ⟨x/(2*Real.pi),by rw [point,mul_div_cancel₀ _ (by positivity : (2:ℝ)*Real.pi ≠ 0)]⟩

theorem Chart.lies (c : Chart H r A B) (z : Circle) : (z : ℂ) ∈ turn '' band r := by
  obtain ⟨x,rfl⟩ := all_points z
  exact ⟨x,real_mem c.pos.le x,circle x⟩

theorem Chart.homeo (c : Chart H r A B) :
    ∃ k : Circle ≃ₜ Circle, ∀ z : Circle, descend H z = (k z:ℂ) := by
  obtain ⟨L,e⟩ := c.unit
  have b (x : ℝ) : descend H (point x) = (point ((L:CircleDeg1Lift) x):ℂ) := by
    rw [point,← circle,c.descend_turn,← e,circle]
    rfl
  have j (z : Circle) : descend H z ∈ Welding.rim := by
    obtain ⟨x,rfl⟩ := all_points z
    rw [b]
    exact Welding.unit_circle _
  let f : Circle → Circle := fun z => Welding.onCircle _ (j z)
  have a : Injective f := fun z w h => Subtype.ext
    (c.descend_inj (c.lies z) (c.lies w) (congrArg (fun x : Circle => (x:ℂ)) h))
  have v : Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := all_points z
    refine ⟨point ((↑L⁻¹:CircleDeg1Lift) x),Subtype.ext ?_⟩
    have t := b ((↑L⁻¹:CircleDeg1Lift) x)
    rw [CircleDeg1Lift.units_apply_inv_apply] at t
    exact t
  let E := Equiv.ofBijective f ⟨a,v⟩
  have s : Continuous (fun z : Circle => descend H z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨x,hx,hz⟩ := c.lies z
    have t : AnalyticAt ℂ (descend H) (z:ℂ) := hz ▸ c.descend_hol hx
    exact t.continuousAt.comp continuous_subtypeVal.continuousAt
  have u : Continuous E := s.subtype_mk (fun z => show descend H z ∈ sphere 0 1 from Welding.rim_sphere ▸ j z)
  exact ⟨u.homeoOfEquivCompactToT2,fun _ => rfl⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
