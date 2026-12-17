module

public import ANNS.ChapterIII.BiholomorphicDifferential

/-! # ANNS III.1, pp.373, 375. Holomorphic maps in coordinates and push-forward of vector fields -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Biholomorphic

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

variable {n m : ℕ} {D : Set (H n)} {S : Set (H m)}
    {A : H n → H m} {B : H m → H n}

theorem analytic_map [FiniteDimensional ℂ E] {P : E → H m} (ho : IsOpen U)
    (hp : DifferentiableOn ℂ P U) : AnalyticOnNhd ℂ P U :=
  analyticOnNhd_pi_iff.mpr fun i ↦ Oka.Cauchy.analyticOnNhd_of_differentiableOn ho
    fun _ hx ↦ (differentiableAt_pi.mp (hp.differentiableAt (ho.mem_nhds hx)) i
      ).differentiableWithinAt

theorem of_differentiable (ho : IsOpen D) (ht : IsOpen S)
    (hA : DifferentiableOn ℂ A D) (hB : DifferentiableOn ℂ B S)
    (h : MapsTo A D S) (k : MapsTo B S D) (hl : LeftInvOn B A D) (hr : RightInvOn B A S) :
    Biholomorphic A B D S := ⟨ho,ht,analytic_map ho hA,analytic_map ht hB,h,k,hl,hr⟩

def pushed (A : H n → H m) (B : H m → H n) (v : H n → H n) (z : H m) :=
  fderiv ℂ A (B z) (v (B z))

theorem pushed_apply (h : Biholomorphic A B D S) (v : H n → H n) {z : H n} (hz : z ∈ D) :
    pushed A B v (A z) = hol A z *ᵥ v z := by rw [pushed,h.left hz,hol_mulVec]

theorem pushed_analytic (h : Biholomorphic A B D S) {v : H n → H n}
    (hv : DifferentiableOn ℂ v D) : AnalyticOnNhd ℂ (pushed A B v) S := by
  apply analytic_map h.target
  intro z hz
  have hb := (h.backward z hz).differentiableAt
  have ha := (h.forward _ (h.invMap hz)).fderiv.differentiableAt
  have hr := hv.differentiableAt (h.source.mem_nhds (h.invMap hz))
  exact ((ha.comp z hb).clm_apply (hr.comp z hb)).differentiableWithinAt

theorem pushed_inverse (h : Biholomorphic A B D S) (v : H n → H n) :
    EqOn (pushed B A (pushed A B v)) v D := by
  intro z hz
  rw [pushed,pushed,h.left hz]
  exact h.left_deriv hz (v z)

end ANNS.ChapterIII.Biholomorphic
