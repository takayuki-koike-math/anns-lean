module

public import ANNS.ChapterIII.SurfaceChartRead

/-! # ANNS III.2.71–72. The local ring map of a centred affine chart -/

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

theorem shear {A : Type} [CommRing A] (x y a : A) :
    Ideal.span {x,y - x * a} = Ideal.span {x,y} := by
  rw [Ideal.span_insert,Ideal.span_insert x {y}]
  have hx (b : A) : x * a ∈ Ideal.span {x} ⊔ Ideal.span {b} :=
    Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  apply le_antisymm
  · exact sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (hx y)))
  refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  have h := Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (y - x * a)))
    (hx (y - x * a))
  rwa [sub_add_cancel] at h

/-- The stalk map has centred point-blowup coordinates. -/
def HasChart {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) : Prop := ∃ x y s t, Chart f x y s t

/-- Translate the slope upstairs, and shear one parameter downstairs by the
same scalar. No preservation of a fixed tangent direction is required. -/
theorem of_formula (u : N.object ⟶ M.object) (d : Center N q 1)
    (c : Center M (u.val.base q) 1) (i : Fin 2) (a : ℂ)
    (h : ∀ᶠ z in 𝓝 q, c.e (u.val.base z) i = d.e z 1 ∧
      c.e (u.val.base z) (i.succAbove 0) = d.e z 1 * (d.e z 0 + a)) :
    HasChart (sharp u q) := by
  let b := LocalCoordinates.scalar M.object (u.val.base q) a
  refine ⟨coordinate c i,coordinate c (i.succAbove 0) - coordinate c i * b,
    coordinate d 1,coordinate d 0,?_,?_,?_,?_,coordinate_nonzero d 1,residues u q⟩
  · rw [shear,coordinate_pair c i]
  · exact coordinate_pair d 1
  · apply chart_injective d
    apply Subtype.ext
    rw [read,coordinate_value]
    apply Germ.coe_eq.mpr
    filter_upwards [(chartProbe d).continuous.eventually
      (show ∀ᶠ z in 𝓝 ((chartProbe d).fn 0), _ by rw [TestMap.zero]; exact h),
      d.e.open_target.eventually_mem d.target] with z hz ht
    exact hz.1.trans (congrFun (d.e.right_inv ht) 1)
  apply chart_injective d
  have hb : sharp u q b = LocalCoordinates.scalar N.object q a := local_scalar u q a
  rw [map_sub,map_mul,hb,map_sub,map_mul,map_mul,coordinate_value,coordinate_value]
  apply Subtype.ext
  change _ - _ * _ = _ * _
  rw [read,read,read_scalar]
  apply Germ.coe_eq.mpr
  filter_upwards [(chartProbe d).continuous.eventually
    (show ∀ᶠ z in 𝓝 ((chartProbe d).fn 0), _ by rw [TestMap.zero]; exact h),
    d.e.open_target.eventually_mem d.target] with z hz ht
  change c.e (u.val.base (d.e.symm z)) (i.succAbove 0) -
    c.e (u.val.base (d.e.symm z)) i * a = z 1 * z 0
  rw [show (chartProbe d).fn z = d.e.symm z from rfl] at hz
  rw [hz.2,hz.1,d.e.right_inv ht]
  ring

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
