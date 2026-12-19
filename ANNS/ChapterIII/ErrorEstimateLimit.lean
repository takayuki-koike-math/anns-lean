module

public import ANNS.ChapterIII.DefectSandwich

/-! # ANNS III.2.113. The cutoff estimate and the two limiting operations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace ANNS.ChapterIII.L2Existence

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

def allowance (C τ r V D B A : ℝ) : ℝ :=
  Real.sqrt (τ * V^2) + Real.sqrt (C * ((D+r*V)^2 + (B+r*V)^2 + A))

theorem allowance_mono {C τ r V D B A V' D' B' A' : ℝ}
    (hc : 0 ≤ C) (ht : 0 ≤ τ) (hr : 0 ≤ r) (hv : 0 ≤ V) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (ev : V ≤ V') (ed : D ≤ D') (eb : B ≤ B') (ea : A ≤ A') :
    allowance C τ r V D B A ≤ allowance C τ r V' D' B' A' := by
  unfold allowance
  gcongr

theorem allowance_limit {C : ℝ} {τ r V D B A : ℕ → ℝ} {t s v d b a : ℝ}
    (ht : Tendsto τ atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 s))
    (hv : Tendsto V atTop (𝓝 v)) (hd : Tendsto D atTop (𝓝 d))
    (hb : Tendsto B atTop (𝓝 b)) (ha : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun i ↦ allowance C (τ i) (r i) (V i) (D i) (B i) (A i))
      atTop (𝓝 (allowance C t s v d b a)) :=
  (ht.mul (hv.pow 2)).sqrt.add ((tendsto_const_nhds (x := C)).mul
    (((hd.add (hr.mul hv)).pow 2).add ((hb.add (hr.mul hv)).pow 2) |>.add ha)).sqrt

theorem allowance_zero (C v b : ℝ) :
    allowance C 0 0 v 0 b 0 = Real.sqrt (C * b^2) := by
  simp [allowance]

end ANNS.ChapterIII.L2Existence
