module

public import ANNS.ChapterIII.MetricExteriorAgreement
public import ANNS.ChapterIII.NormalPullback
public import ANNS.ChapterIII.CorrectedChart

/-! # ANNS III.1, pp.374–375. Biholomorphisms occurring in Lemmas 8, 9 and 14 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

open Hypersurface Jacobian

variable {F G : H n → H n} {U V : Set (H n)}

theorem affine_biholomorphic (x : H n) {P Q : Mat n} (hl : Q * P = 1) :
    Biholomorphic (affine x P) (fun y ↦ Q *ᵥ (y-x)) univ univ := by
  refine ⟨isOpen_univ,isOpen_univ,?_,?_,mapsTo_univ _ _,mapsTo_univ _ _,?_,?_⟩
  · intro y _
    exact analyticAt_const.add (P.toLin'.toContinuousLinearMap.analyticAt y)
  · intro y _
    have he : AnalyticAt ℂ (fun z : H n ↦ z - x) y := analyticAt_id.sub analyticAt_const
    exact (Q.toLin'.toContinuousLinearMap.analyticAt (y-x)).comp (f := fun z : H n ↦ z - x) (x := y) he
  · intro y _
    change Q *ᵥ (x + P *ᵥ y - x) = y
    rw [add_sub_cancel_left,mulVec_mulVec,hl,one_mulVec]
  · intro y _
    change x + P *ᵥ Q *ᵥ (y - x) = y
    rw [mulVec_mulVec,mul_eq_one_comm.mp hl,one_mulVec,add_sub_cancel]

theorem unitary_chart (x : H n) (P : unitaryGroup (Fin n) ℂ) :
    Biholomorphic (affine x P.val) (fun y ↦ P.valᴴ *ᵥ (y-x)) univ univ :=
  affine_biholomorphic x P.property.1

theorem polynomial_biholomorphic (x : H n) (L : H n ≃L[ℂ] H n) (B : Bilin n) :
    ∃ U V G, 0 ∈ U ∧ x ∈ V ∧ Biholomorphic (polynomial x L.toContinuousLinearMap B) G U V := by
  obtain ⟨Φ,he,h0,hx,hf,hg⟩ := analytic_polynomial_chart x L B
  rw [← he]
  exact ⟨Φ.source,Φ.target,Φ.symm,h0,hx ▸ Φ.map_source h0,Φ.open_source,Φ.open_target,hf,hg,
    Φ.mapsTo,Φ.symm.mapsTo,Φ.leftInvOn,Φ.rightInvOn⟩

theorem coordinates_closed (ha : Smooth a x) (hr : RealNear a x) (hp : (a x).PosDef) :
    extDeriv (form a) x = 0 ↔
      ∃ U V F G, 0 ∈ U ∧ F 0 = x ∧ Biholomorphic F G U V ∧ Formula98 (pullMetric a F) := by
  constructor
  · intro hc
    obtain ⟨L,B,hf⟩ := (lemma_1_9 ha hr hp).mpr hc
    obtain ⟨D,S,g,hd,_,hg⟩ := polynomial_biholomorphic x L B
    exact ⟨D,S,_,g,hd,polynomial_zero ..,hg,hf⟩
  · rintro ⟨D,S,F,G,hd,hx,hf,hn⟩
    exact (closed_iff_symmetric ha hr).mpr (symmetry_of_formula_98 ha (hf.forward 0 hd) hx hn)

theorem adapted_chart {m : ℕ} {ρ : H (m+1) → ℝ} {z : H (m+1)} {r : Fin m → ℝ}
    (A : Adapted ρ z r) :
    ∃ U V G, 0 ∈ U ∧ z ∈ V ∧ Biholomorphic A.chart G U V :=
  polynomial_biholomorphic z A.L A.B

end ANNS.ChapterIII.NormalCoordinates
