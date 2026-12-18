module

public import ANNS.ChapterIII.ResidualEquation
public import ANNS.ChapterIII.ContinuousSectionValues

/-! # ANNS III.2.62. Cancellation modulo a reduced hypersurface from a dense nonvanishing set -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

open ReducedFunctions

theorem dense_zero (h : IsComplexSpace R) (hd : closure B = A)
    {s : Sections R.space U} (hs : ∀ y : U, y.val ∈ B → R.value y s = 0) :
    s ∈ (vanishing R A).onOpen U := by
  rw [vanishing_iff]
  intro p hp
  by_contra hn
  let S := {q : U | R.value q s ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (continuous_value h s) continuous_const
  have hx : Subtype.val '' S ∈ 𝓝 p.val :=
    (U.isOpen.isOpenMap_subtypeVal S ho).mem_nhds ⟨p,hn,rfl⟩
  obtain ⟨_,⟨q,hq,rfl⟩,hq'⟩ := mem_closure_iff_nhds.mp (hd.ge hp) _ hx
  exact hq (hs q hq')

theorem cancel_dense (h : IsComplexSpace R) (hd : closure B = A)
    (hx : x ∈ U) {g : Sections R.space U}
    (hg : ∀ y : U, y.val ∈ B → R.value y g ≠ 0) {b : LocalRing R x}
    (hb : b * germAt R hx g ∈ (vanishing R A).atPoint x) :
    b ∈ (vanishing R A).atPoint x := by
  obtain ⟨V,hv,t,rfl⟩ := R.space.presheaf.exists_germ_eq b
  let W := V ⊓ U
  let i : W ≤ V := inf_le_left
  let j : W ≤ U := inf_le_right
  have hw : x ∈ W := ⟨hv,hx⟩
  have hm : germAt R hw (cut i t * cut j g) ∈ (vanishing R A).atPoint x := by
    rw [map_mul,LocalEquation.germ_cut,LocalEquation.germ_cut]
    exact hb
  obtain ⟨N,hl,ho,hn⟩ := mem_nhds_iff.mp ((vanishing_germ hw _).mp hm)
  let D : Opens R.space := W ⊓ ⟨N,ho⟩
  let l : D ≤ W := inf_le_left
  have hy : x ∈ D := ⟨hw,hn⟩
  have ht : cut (l.trans i) t ∈ (vanishing R A).onOpen D := by
    apply dense_zero h hd
    intro y he
    let p : W := ⟨_,l y.property⟩
    have ha : y.val ∈ A := hd.le (subset_closure he)
    have hz : R.value p (cut i t * cut j g) = 0 := hl y.property.2 p.property ha
    rw [map_mul] at hz
    have hq : R.value p (cut j g) = R.value (U := U) ⟨_,j p.property⟩ g :=
      congrArg (R.germValue y.val) (LocalEquation.germ_cut _ _ _)
    have hr : R.value y (cut (l.trans i) t) = R.value p (cut i t) :=
      congrArg (R.germValue y.val) ((LocalEquation.germ_cut (l.trans i) y.property t).trans (LocalEquation.germ_cut i p.property t).symm)
    exact hr.trans ((mul_eq_zero.mp hz).resolve_right (by rw [hq];exact hg _ he))
  have hc := (vanishing_germ (A := A) hy (cut (l.trans i) t)).mpr
    (Eventually.of_forall fun z hz ha ↦ (vanishing_iff _).mp ht ⟨z,hz⟩ ha)
  rw [LocalEquation.germ_cut] at hc
  exact hc

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
