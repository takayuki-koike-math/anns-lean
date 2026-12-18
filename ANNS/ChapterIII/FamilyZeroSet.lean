module

public import ANNS.ChapterIII.HypersurfaceOrder
public import ANNS.ChapterIII.RegularIdentity

/-! # ANNS III.2.62. The zero locus and support detected by positive order -/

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

def zeros (F : Family R) : Set R.space := {p | ¬ IsUnit (F.germ p)}

theorem value_zero_iff {f : Sections R.space U}
    (hf : ∀ p : U, Associated (F.germ p.val) (germAt R p.property f)) (p : U) :
    p.val ∈ zeros F ↔ R.value p f = 0 := by
  rw [show R.value p f = R.germValue _ (germAt R p.property f) from rfl,R.germValue_eq_zero]
  exact not_congr ⟨(hf p).isUnit,(hf p).symm.isUnit⟩

theorem analytic_zeros (F : Family R) : AnalyticSubset R (zeros F) := by
  intro x
  obtain ⟨U,hx,f,hf⟩ := F.local_eq x
  exact ⟨U,hx,1,fun _ ↦ f,fun p ↦ by rw [value_zero_iff hf];simp⟩

theorem exponent_pos (ha : Hypersurface R A) :
    0 < exponent A F ↔ A ⊆ zeros F := by
  rw [← Order.one_le_iff_pos,← Nat.cast_one (R := ℕ∞),le_exponent]
  constructor
  · intro h x hx
    have hmem := h x hx
    rw [pow_one] at hmem
    exact fun hu ↦ (vanishing R A).mem_support.mp ((support_vanishing ha.2.1).ge hx)
      (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  intro hz x hx
  obtain ⟨U,hu,f,hf⟩ := F.local_eq x
  obtain ⟨a,_,he⟩ := Branches.principal ha x
  rw [pow_one,he,Ideal.mem_span_singleton,(hf ⟨_,hu⟩).dvd_iff_dvd_right,
    ← Ideal.mem_span_singleton,← he,vanishing_germ hu f]
  exact Eventually.of_forall fun y hy h ↦ (value_zero_iff hf ⟨_,hy⟩).mp (hz h)

theorem exponent_nonzero (ha : Hypersurface R A) :
    exponent A F ≠ 0 ↔ A ⊆ zeros F := (pos_iff_ne_zero.symm.trans (exponent_pos ha))

theorem interior_zeros (h : IsComplexManifold R) :
    x ∈ interior (zeros F) ↔ F.germ x = 0 := by
  obtain ⟨U,hu,f,hf⟩ := F.local_eq x
  let p : U := ⟨x,hu⟩
  rw [mem_interior_iff_mem_nhds]
  have hr := Components.manifold_reduced h
  have hg : F.germ x = 0 ↔ germAt R hu f = 0 :=
    ⟨fun he ↦ zero_dvd_iff.mp (he ▸ (hf p).dvd),
      fun he ↦ zero_dvd_iff.mp (he ▸ (hf p).symm.dvd)⟩
  rw [hg]
  constructor
  · intro hx
    let V : Opens R.space := U ⊓ ⟨interior (zeros F),isOpen_interior⟩
    let i : V ≤ U := inf_le_left
    have hv : x ∈ V := ⟨hu,mem_interior_iff_mem_nhds.mpr hx⟩
    have he : cut i f = 0 := by
      refine ReducedFunctions.ext (example_2_31_i h) hr fun y ↦ ?_
      rw [map_zero]
      have e : R.value y (cut i f) = R.value (U := U) ⟨_,i y.property⟩ f :=
        congrArg (R.germValue y.val) (LocalEquation.germ_cut i y.property f)
      exact e.trans ((value_zero_iff hf _).mp (interior_subset y.property.2))
    rw [← LocalEquation.germ_cut i hv,he,map_zero]
  intro hx
  obtain ⟨W,i,_,hw,he⟩ := equal_near f 0 hu hu (by rw [map_zero,hx])
  filter_upwards [W.isOpen.mem_nhds hw] with y hy
  refine (value_zero_iff hf ⟨_,i hy⟩).mpr ?_
  have e := congrArg (R.germValue y) (LocalEquation.germ_cut i hy f)
  rw [he,map_zero,map_zero,map_zero] at e
  exact e.symm

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
