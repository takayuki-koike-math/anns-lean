module

public import ANNS.ChapterIII.SurfaceChartTransport

/-! # ANNS III.2.71–72. The strict drop on the actual stalks of the manifold blowdown -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
open IsLocalRing ANNS.ChapterIII.ComplexTangent PointBlowup
open scoped ENat LinearAlgebra.Projectivization
open PointPrincipal
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Atlas X} {N : Atlas Y} {p : X} {q : Y} {n m k : ℕ}

/-- Every residual point upstairs has smaller colength, in the local rings
of the actual blowup. The factor is written intrinsically as a power of the
extended maximal ideal. -/
theorem HasChart.transform {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsDomain B]
    {f : A →+* B} (h : HasChart f) {Q : Ideal A}
    (hn : Q ≠ ⊤) (hq : maximalIdeal A ≤ Q.radical) :
    ∃ m : ℕ, 0 < m ∧ HasOrder Q m ∧ ∃ J : Ideal B,
      Ideal.map f Q = Ideal.map f (maximalIdeal A) ^ m * J ∧
      maximalIdeal B ≤ J.radical ∧
      Module.length B (B ⧸ J) + 1 ≤ Module.length A (A ⧸ Q) ∧
      Module.length A (A ⧸ Q) < ⊤ := by
  obtain ⟨x,y,s,t,h⟩ := h
  obtain ⟨m,hm,ho,he,hj,hb⟩ := h.step hn hq
  refine ⟨m,hm,ho,_,?_,hj,hb⟩
  rw [h.pull_max,Ideal.span_singleton_pow,he]

variable {x : R.space} {I : DefiningIdeal R} (h : IsComplexManifold R)
    (hp : h.chart.dimension x = 1+1)

theorem blowdown_drop (hn : I.atPoint x ≠ ⊤)
    (hq : maximalIdeal (LocalRing R x) ≤ (I.atPoint x).radical)
    (y : (blowup h hp).space) (hy : (blowdown h hp).val.base y = x) :
    ∃ m : ℕ, 0 < m ∧ HasOrder (I.atPoint x) m ∧
      ∃ J : Ideal (LocalRing (blowup h hp) y),
        (extendIdeal (blowdown h hp) I).atPoint y =
          (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint y ^ m * J ∧
        maximalIdeal (LocalRing (blowup h hp) y) ≤ J.radical ∧
        Order.coheight J + 1 ≤ Order.coheight (I.atPoint x) ∧
        Order.coheight (I.atPoint x) < ⊤ := by
  have := (corollary_2_5 h).2 ((blowdown h hp).val.base y) |>.1
  have := (corollary_2_5 (PointBlowup.manifold h hp).1).2 y |>.2.1
  obtain ⟨m,hm,ho,J,he,hj,hl,hf⟩ := (blowdown_chart h hp y hy).transform (Q := I.atPoint ((blowdown h hp).val.base y))
    (by rwa [hy]) (by rwa [hy])
  have hfib : Ideal.map (sharp (blowdown h hp) y) (maximalIdeal (LocalRing R ((blowdown h hp).val.base y))) =
      (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint y := by
    have hv : (vanishing R {x}).atPoint ((blowdown h hp).val.base y) = maximalIdeal (LocalRing R ((blowdown h hp).val.base y)) := by
      rw [hy,point_stalk]
    rw [← hv,← extended_stalk]
    exact blowdown_of_reduction h hp
      (I := vanishing R {x}) (m := 1) (reduces_of_eq (by rw [point_stalk,pow_one])) y hy
      |>.trans (pow_one _)
  rw [hfib] at he
  rw [quotient_length,quotient_length] at hl
  rw [quotient_length] at hf
  rw [hy] at ho hl hf
  exact ⟨m,hm,ho,J,(extended_stalk _ _ _).trans he,hj,hl,hf⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
