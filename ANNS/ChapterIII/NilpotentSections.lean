module

public import ANNS.ChapterIII.NilradicalSheaf

/-! # ANNS III.2.52. A common nilpotence bound for finitely many generators near a point -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

theorem shrink_one (hx : x ∈ U) (s : Sections R.space U)
    (h : IsNilpotent (germAt R hx s)) :
    ∃ (V : Opens R.space) (i : V ≤ U), x ∈ V ∧
      IsNilpotent (R.space.presheaf.map (homOfLE i).op s) := by
  obtain ⟨d,hd⟩ := h
  have he : germAt R hx (s ^ d) = germAt R hx 0 := by rw [map_pow,hd,map_zero]
  obtain ⟨V,hv,i,j,e⟩ := R.space.presheaf.germ_eq x hx hx _ _ he
  exact ⟨V,i.le,hv,d,(map_pow (R.space.presheaf.map i.op).hom s d).symm.trans
    (e.trans (map_zero (R.space.presheaf.map j.op).hom))⟩

theorem shrink (hx : x ∈ U) (s : Fin m → Sections R.space U)
    (h : ∀ a, IsNilpotent (germAt R hx (s a))) :
    ∃ (V : Opens R.space) (i : V ≤ U), x ∈ V ∧
      ∀ a, IsNilpotent (R.space.presheaf.map (homOfLE i).op (s a)) := by
  choose D i hd hh using fun a ↦ shrink_one hx (s a) (h a)
  have ev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ a, y ∈ D a :=
    (U.isOpen.eventually_mem hx).and (eventually_all.mpr fun a ↦ (D a).isOpen.eventually_mem (hd a))
  obtain ⟨W,hw,ho,hxW⟩ := mem_nhds_iff.mp ev
  let V : Opens R.space := ⟨W,ho⟩
  have j (a) : V ≤ D a := fun _ hy ↦ (hw hy).2 a
  refine ⟨V,fun _ hy ↦ (hw hy).1,hxW,fun a ↦ ?_⟩
  have hn := (hh a).map (R.space.presheaf.map (homOfLE (j a)).op).hom
  change IsNilpotent (R.space.presheaf.map (homOfLE (j a)).op
    (R.space.presheaf.map (homOfLE (i a)).op (s a))) at hn
  rw [← CommRingCat.comp_apply,← Functor.map_comp] at hn
  exact hn

theorem span_nil {S : Type} [CommRing S] (a : Fin m → S)
    (h : ∀ i, IsNilpotent (a i)) : IsNilpotent (Ideal.span (Set.range a)) := by
  have hf : (Ideal.span (Set.range a)).FG := Submodule.fg_span (Set.finite_range a)
  apply hf.isNilpotent_iff_le_nilradical.mpr
  rw [Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact h i

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
