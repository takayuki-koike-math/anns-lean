module

public import ANNS.ChapterIII.WeierstrassLocalOrder

/-! # ANNS v1.2 p.516. The order of the hyperplane section is exactly three -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

theorem origin_unit {p : Torus L} (hp : p ≠ 0) : IsUnit (originEq L p) := by
  by_contra h
  have he : p ∈ Along.zeros (Principal.equation (smooth L) (origin L)) := h
  rw [equation_zeros] at he
  exact hp he

theorem firstEntry_order :
    Associated (germAt (surface L) (zero_patch L) (firstEntry L)) (originEq L 0 ^ 3) := by
  let a := parameter L 0
  let b := Y₀ L ∘ a
  have ha : (torusAtlas L).Good a 0 := parameter_good L 0
  have e : a 0 = 0 := parameter_self L 0
  have hb : (torusAtlas L).Good b 0 := ha.postcomp (by rw [e]; exact Y₀_analytic L)
  have hh : ∀ᶠ x in 𝓝 (0 : Torus L), x ∈ patchAt L 2 ∧ (torusAtlas L).Good a x ∧
      (torusAtlas L).Good b x ∧ entry L 2 0 x * b x = a x ^ 3 :=
    ((patchAt L 2).isOpen.eventually_mem (zero_patch L)).and
      (ha.near.and (hb.near.and (entry_parameter L)))
  obtain ⟨S,hs,ho,hx⟩ := mem_nhds_iff.mp hh
  let D : Opens (Torus L) := ⟨S,ho⟩
  have hD : (0:Torus L) ∈ D := hx
  have i : D ≤ patchAt L 2 := fun _ h ↦ (hs h).1
  let t := Atlas.ofGood (torusAtlas L) D a (fun _ h ↦ (hs h).2.1)
  let u := Atlas.ofGood (torusAtlas L) D b (fun _ h ↦ (hs h).2.2.1)
  have hu : IsUnit (germAt (surface L) hD u) := by
    by_contra h
    have h0 := ((surface L).value_eq_zero ⟨(0 : Torus L),hD⟩ u).mpr h
    rw [Atlas.value] at h0
    change Y₀ L (a 0) = 0 at h0
    rw [e,Y₀_zero] at h0
    norm_num at h0
  let ur : Sections (surface L).space D := u
  let tr : Sections (surface L).space D := t
  have hc : cut (R:=surface L) i (firstEntry L) * ur = tr ^ 3 := by
    apply Subtype.ext
    funext p
    exact (hs p.property).2.2.2
  have he := congrArg (germAt (surface L) hD) hc
  rw [map_mul,germ_cut,map_pow] at he
  change IsUnit (germAt (surface L) hD ur) at hu
  refine (associated_mul_unit_left _ _ hu).symm.trans ?_
  rw [he]
  obtain ⟨v,hv⟩ := parameter_assoc L hD t (fun _ ↦ rfl)
  refine ⟨v ^ 3,?_⟩
  rw [Units.val_pow_eq_pow_val,← mul_pow]
  exact congrArg (· ^ 3) hv

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
