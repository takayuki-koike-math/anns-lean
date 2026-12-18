module

public import ANNS.ChapterIII.FractionStalk
public import ANNS.ChapterIII.UniformRelations
public import ANNS.ChapterIII.SpaceCoherence

/-! # ANNS III.2.67. Non-zero-divisors persist locally on any coherent ringed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

open QuotientCoherence

/-- A family of local generators for the annihilator becomes identically zero
near a point at which the annihilator is zero. No reducedness is assumed. -/
theorem regular_near (h : CoherentRing (structureSheaf R)) {a : Sections R.space U}
    (hx : x ∈ U) (ha : germAt R hx a ∈ (LocalRing R x)⁰) :
    ∃ (V : Opens R.space) (i : V ≤ U), x ∈ V ∧ Regular R (cut i a) := by
  obtain ⟨W,i,hw,L,fL,G,hG⟩ := local_relations h (fun _ : Fin 1 ↦ a) hx
  have hz (l : L) : germAt R hw (G l 0) = 0 := by
    apply mem_nonZeroDivisors_iff_right.mp ha
    simpa only [Fin.sum_univ_one] using (hG x hw).relations l
  have he (l : L) : germR (structureSheaf R) hw (G l 0) =
      germR (structureSheaf R) hw 0 := by
    rw [← forgetStalk_germ,map_zero]
    exact (congrArg (forgetStalk R x) (hz l)).trans (map_zero _)
  obtain ⟨V,j,hv,hj⟩ := finite_germ_equalities (R := structureSheaf R) hw
    (fun l ↦ G l 0) (fun _ ↦ 0) he
  have hzero (l : L) : cut j (G l 0) = 0 :=
    (show cut j (G l 0) = cut j 0 from hj l).trans (map_zero _)
  refine ⟨V,j.trans i,hv,fun p ↦ ?_⟩
  rw [LocalEquation.germ_cut,mem_nonZeroDivisors_iff_right]
  intro y hy
  obtain ⟨b,hb⟩ := (hG p.val (j p.property)).spans (fun _ ↦ y) (by
    simpa only [Fin.sum_univ_one] using hy)
  have H (l : L) : germAt R (j p.property) (G l 0) = 0 := by
    rw [← LocalEquation.germ_cut j p.property,hzero,map_zero]
  exact (hb 0).symm.trans (Finset.sum_eq_zero fun l _ ↦ by rw [H,mul_zero])

theorem extends_coherent (h : CoherentRing (structureSheaf R)) (x : R.space) :
    ExtendsRegular R x := by
  intro b
  obtain ⟨U,hx,a,ha⟩ := R.space.presheaf.exists_germ_eq b.val
  have he : germAt R hx a = b.val := ha
  obtain ⟨V,i,hv,hr⟩ := regular_near h hx (he.symm ▸ b.property)
  exact ⟨V,hv,cut i a,hr,(LocalEquation.germ_cut _ _ _).trans he⟩

def stalkEquivSpace (h : IsComplexSpace R) (x : R.space) :
    (presheaf R).stalk x ≃+* Q R x :=
  RingEquiv.ofBijective (value R x)
    ⟨value_injective R x,value_surjective (extends_coherent h.coherent x)⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
