module

public import ANNS.ChapterIII.LineOrder
public import ANNS.ChapterIII.TaylorOrder
public import ANNS.ChapterIII.ManifoldLocalRings

/-! # ANNS III.2.61. Pointwise multiplicity on manifolds, in any centred holomorphic coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open Hardy ComplexGeometry ANNS.ChapterII.Ringed
open scoped Weierstrass

variable {R : LocRingSpC} {x : R.space} {g : LocalRing R x}

def euclidean (e : LocalRing R x ≃+* HolGerm (ι → ℂ)) :
    LocalRing R x ≃+* HolGerm (W ι) :=
  e.trans (linearEquiv (EuclideanSpace.equiv ι ℂ))

def inChart (h : ModeledAt R x n) : LocalRing R x ≃+* HolGerm (W (Fin n)) :=
  euclidean h.germs

/-- Any Taylor series representing the germ in the given coordinates, not just
the series chosen by the proof of analyticity. -/
theorem definition_2_61 (e : LocalRing R x ≃+* HolGerm (W ι))
    {f : W ι → ℂ} {P : FormalMultilinearSeries ℂ (W ι) ℂ}
    (hP : HasFPowerSeriesAt f P 0) (he : e g = ofFun f hP.analyticAt) :
    pointOrder g = taylorOrder (coefficients P) := by
  rw [← pointOrder_equiv e,he,taylorOrder_eq hP]

theorem chart_series (h : ModeledAt R x n) (g : LocalRing R x) :
    ∃ P, HasFPowerSeriesAt (inChart h g).representative P 0 ∧
      pointOrder g = taylorOrder (coefficients P) := by
  obtain ⟨P,hP⟩ := (inChart h g).representative_analytic
  exact ⟨P,hP,definition_2_61 (inChart h) hP (germ_eq _).symm⟩

theorem pointOrder_top (h : IsComplexManifold R) :
    pointOrder g = ⊤ ↔ g = 0 := by
  let := ((corollary_2_5 h).2 x).1
  exact pointOrder_eq_top

theorem minimum_degree (h : IsComplexManifold R)
    (e : LocalRing R x ≃+* HolGerm (W ι))
    {f : W ι → ℂ} {P : FormalMultilinearSeries ℂ (W ι) ℂ}
    (hP : HasFPowerSeriesAt f P 0) (he : e g = ofFun f hP.analyticAt) (hg : g ≠ 0) :
    ∃ α : ι → ℕ, coefficients P α ≠ 0 ∧
      pointOrder g = ((∑ i, α i : ℕ) : ℕ∞) ∧
      ∀ β, coefficients P β ≠ 0 → ∑ i, α i ≤ ∑ i, β i := by
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (mt (pointOrder_top h).mp hg)
  obtain ⟨α,hα,ha,hmin⟩ := taylorOrder_min ((definition_2_61 e hP he).symm.trans hk.symm)
  exact ⟨α,hα,ha.symm ▸ hk.symm,ha.symm ▸ hmin⟩

theorem disc_order (e : LocalRing R x ≃+* HolGerm ℂ)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (he : e g = ofFun f hf) :
    pointOrder g = analyticOrderAt f 0 := by
  rw [← pointOrder_equiv e,he,one_variable hf]

end ANNS.ChapterIII.VanishingOrder
