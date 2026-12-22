module

public import ANNS.ChapterIII.IntersectionComponents
public import ANNS.ChapterIII.SmoothEquation
public import ANNS.ChapterIII.OpenSmoothLocus

/-! # ANNS III.2.143. Uniqueness of the global prime through a smooth hypersurface point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

theorem principal_eq {S : Type} [CommRing S] [IsLocalRing S] {I : Ideal S} {p : S}
    (hs : ¬ I ≤ maximalIdeal S ^ 2) (hi : I ≤ Ideal.span {p})
    (hp : p ∈ maximalIdeal S) : I = Ideal.span {p} := by
  refine le_antisymm hi ?_
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨a,ha,hne⟩ := Set.not_subset.mp (show ¬ (I : Set S) ⊆ ↑(maximalIdeal S ^ 2) from hs)
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp (hi ha)
  have hu : IsUnit u := by
    by_contra hn
    rw [sq] at hne
    exact hne (Ideal.mul_mem_mul hp hn)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  have he := I.mul_mem_right y ha
  rwa [mul_assoc,hy,mul_one] at he

variable (ha : Hypersurface R Z) (hr : x ∈ Reduction.regularPart R Z)
    {P Q : Weil.Component R}

include ha hr in
theorem smooth_ideal (hs : P.val ⊆ Z) (hx : x ∈ P.val) :
    (vanishing R Z).atPoint x = (vanishing R P.val).atPoint x := by
  have e := equation_span ha.1 P x
  have hl : (vanishing R Z).atPoint x ≤ (vanishing R P.val).atPoint x :=
    Branches.germ_antitone x (Branches.set_le.mpr (Eventually.of_forall (fun _ => @hs _)))
  exact (principal_eq (Along.not_in_square ha hr) (hl.trans_eq e)
    (Along.generator_nonunit P.property.1 hx e)).trans e.symm

include ha hr in
theorem smooth_germ (hs : P.val ⊆ Z) (hx : x ∈ P.val) :
    Z =ᶠ[𝓝 x] P.val :=
  setGerm_eq.mp (Branches.eq_of_ideals (example_2_31_i ha.1)
    (Branches.analytic_all.mp ha.2.1 x) (Branches.analytic_all.mp P.property.1 x)
    (smooth_ideal ha hr hs hx))

include ha hr in
theorem smooth_prime (hs : P.val ⊆ Z) (hx : x ∈ P.val) :
    x ∈ Reduction.regularPart R P.val := by
  obtain ⟨n,hn⟩ := SmoothLocus.regularPart_iff.mp hr
  exact SmoothLocus.regularPart_iff.mpr ⟨n,(SmoothLocus.congr (smooth_germ ha hr hs hx)).mp hn⟩

include ha hr in
theorem unique_prime (hs : P.val ⊆ Z) (hx : x ∈ P.val)
    (ht : Q.val ⊆ Z) (hy : x ∈ Q.val) : P = Q := by
  obtain ⟨p,hp,hl⟩ := exists_local_prime ha.1 (P:=P) hx
  apply local_unique ha.1 hp hl
  change (vanishing R Q.val).atPoint x ≤ _
  rw [← smooth_ideal ha hr ht hy,smooth_ideal ha hr hs hx]
  exact hl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection