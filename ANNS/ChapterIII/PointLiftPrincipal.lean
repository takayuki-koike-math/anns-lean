module

public import ANNS.ChapterIII.OpenMapDomain

/-! # ANNS III.2.71–72. Choosing a generating coordinate without reducing the test space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

theorem pivot {A : Type} [CommRing A] [IsLocalRing A] {ι : Type} [Fintype ι]
    (b : ι → A) {a : A} (ha : a ∈ A⁰)
    (he : Ideal.span (range b) = Ideal.span {a}) :
    ∃ i, ∀ j, b i ∣ b j := by
  have hv (j : ι) : a ∣ b j := by
    apply Ideal.mem_span_singleton.mp
    rw [← he]
    exact Ideal.subset_span ⟨j,rfl⟩
  choose v h using hv
  have hm : a ∈ Ideal.span (range b) := by
    rw [he]; exact Ideal.subset_span (mem_singleton _)
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  change ∑ j, w j * b j = a at hw
  have ht : ∑ j, w j * v j = 1 := by
    apply sub_eq_zero.mp
    apply ha.1
    rw [mul_sub,mul_one,Finset.mul_sum]
    refine sub_eq_zero.mpr (Eq.trans (Finset.sum_congr rfl ?_) hw)
    intro j _
    rw [h j,mul_left_comm]
  have hu : ∃ i, IsUnit (v i) := by
    by_contra! hn
    have e : ∑ j, w j * v j ∈ maximalIdeal A :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hn j)
    rw [ht] at e
    exact e isUnit_one
  obtain ⟨i,hi⟩ := hu
  obtain ⟨u,hu⟩ := hi
  have hi' : b i ∣ a := by
    refine ⟨↑(u⁻¹),?_⟩
    rw [h i,← hu,mul_assoc,Units.mul_inv,mul_one]
  exact ⟨i,fun j => hi'.trans ⟨v j,h j⟩⟩

def offset (p : Ω) (i : Fin m) : Sections (model Ω).space ⊤ :=
  (show Sections (model Ω).space ⊤ from coord Ω i) - (model Ω).scalar (p.val i)

theorem offset_germ (p : Ω) (i : Fin m) :
    globalGerm (model Ω) p (offset p i) = parameter p i := by
  rw [offset,map_sub]
  rfl

theorem generating (f : R ⟶ model Ω) (p : Ω) (hx : f.val.base x = p)
    (hi : Modules.Invertible (extendIdeal f (vanishing (model Ω) {p})).asModule) :
    ∃ i, ∀ j, globalGerm R x (pull f (offset p i)) ∣ globalGerm R x (pull f (offset p j)) := by
  subst p
  obtain ⟨a,ha,he⟩ := (invertible_iff_local.mp hi).germs x
  apply pivot _ ha
  rw [extended_stalk,point_stalk,parameter_span,Ideal.map_span,← range_comp] at he
  rw [← he]
  congr 2
  funext i
  rw [Function.comp_apply,← offset_germ]
  exact (local_global f x _).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates
