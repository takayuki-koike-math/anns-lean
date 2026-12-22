module

public import ANNS.ChapterIII.SurfaceChartExceptional

/-! # ANNS III.2.71–72. Transport through an open identification of the base -/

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

theorem HasChart.pre {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing D] {f : A →+* B}
    (h : HasChart f) (e : D ≃+* A) : HasChart (f.comp e.toRingHom) := by
  obtain ⟨x,y,s,t,h⟩ := h
  have heq (z : A) : e.toRingHom (e.symm z) = z := e.apply_symm_apply z
  refine ⟨e.symm x,e.symm y,s,t,?_,h.above,?_,?_,h.nz,?_⟩
  · let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective e.toRingHom e.surjective
    have he : Ideal.map e.toRingHom (Ideal.span {e.symm x,e.symm y}) = maximalIdeal A := by
      rw [h.base,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
      simp only [heq]
    rw [← (Ideal.span {e.symm x,e.symm y}).comap_map_of_bijective
      e.toRingHom e.bijective,he,maximalIdeal_comap]
  · simpa only [RingHom.comp_apply,heq]
      using h.first
  · simpa only [RingHom.comp_apply,heq]
      using h.second
  · intro b
    obtain ⟨a,ha⟩ := h.coeff b
    exact ⟨e.symm a,by simpa only [RingHom.comp_apply,heq] using ha⟩

theorem pre_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (π : S ⟶ T) (y : S.space) (h : HasChart (sharp π y)) : HasChart (sharp (π ≫ i) y) := by
  rw [sharp_comp]
  exact h.pre (openStalk i (π.val.base y))

variable {x : R.space} (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)

theorem blowdown_chart (y : (blowup h hp).space) (hy : (blowdown h hp).val.base y = x) :
    HasChart (sharp (blowdown h hp) y) := by
  let := h.hausdorff
  let i := h.chart.identification.hom
  have : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  exact pre_open i (origin h hp).morphism y (has_chart (origin h hp) hy)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
