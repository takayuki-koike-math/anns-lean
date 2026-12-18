module

public import ANNS.ChapterIII.CrossingEquation

/-! # ANNS III.2.69. From an associated pair of germs to a single unit on an actual open neighbourhood. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

theorem unit_rep (u : (LocalRing R x)ˣ) :
    ∃ (V : Opens R.space) (hv : x ∈ V) (v : (Sections R.space V)ˣ),
      germAt R hv v.val = u.val := by
  obtain ⟨U,hu,a,he⟩ := R.space.presheaf.exists_germ_eq u.val
  have ha : IsUnit (germAt R hu a) := he.symm ▸ u.isUnit
  obtain ⟨V,i,j,hv,hd⟩ := local_division hu hu (ha.dvd : germAt R hu a ∣
    germAt R hu (1 : Sections R.space U))
  rw [map_one] at hd
  exact ⟨V,hv,(isUnit_of_dvd_one hd).unit,(germ_cut i hv a).trans he⟩

theorem unit_equation {f : Sections R.space U} {g : Sections R.space V}
    (hu : x ∈ U) (hv : x ∈ V) (h : Associated (germAt R hu f) (germAt R hv g)) :
    ∃ (W : Opens R.space) (i : W ≤ U) (j : W ≤ V), x ∈ W ∧
      ∃ w : (Sections R.space W)ˣ, cut i f = w.val * cut j g := by
  obtain ⟨u,he⟩ := h.symm
  obtain ⟨Z,hz,v,hv'⟩ := unit_rep u
  let a : Z ⊓ V ≤ Z := inf_le_left
  let b : Z ⊓ V ≤ V := inf_le_right
  have hx : x ∈ Z ⊓ V := ⟨hz,hv⟩
  have e : germAt R hu f = germAt R hx (cut a v.val * cut b g) := by
    rw [map_mul,germ_cut,germ_cut,hv',mul_comm,he]
  obtain ⟨W,i,j,hw,eq⟩ := equal_near _ _ hu hx e
  refine ⟨W,i,j.trans b,hw,Units.map (cut (j.trans a)) v,?_⟩
  rw [eq,map_mul,cut_cut a,cut_cut b]
  rfl

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
