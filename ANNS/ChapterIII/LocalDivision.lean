module

public import ANNS.ChapterIII.ProductEquation
public import ANNS.ChapterIII.StalkInclusions

/-! # ANNS III.2.60. Divisibility in a local ring holds on some open neighborhood -/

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

namespace LocalEquation

open AnalyticGeometry.Codimension

abbrev cut (i : V ≤ U) : Sections R.space U →+* Sections R.space V :=
  (R.space.presheaf.map (homOfLE i).op).hom

theorem germ_cut (i : V ≤ U) (hx : x ∈ V) (s : Sections R.space U) :
    germAt R hx (cut i s) = germAt R (i hx) s := germAt_res _ _ _

theorem cut_cut (i : V ≤ U) (j : W ≤ V) (s : Sections R.space U) :
    cut j (cut i s) = cut (j.trans i) s := by
  apply TopCat.Presheaf.section_ext R.space.sheaf W
  intro x hx
  change germAt R hx _ = germAt R hx _
  rw [germ_cut,germ_cut,germ_cut]

theorem cut_self (s : Sections R.space U) : cut le_rfl s = s := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  exact fun _ hx ↦ germ_cut le_rfl hx s

theorem equal_near (f : Sections R.space U) (g : Sections R.space V)
    (hu : x ∈ U) (hv : x ∈ V) (he : germAt R hu f = germAt R hv g) :
    ∃ (W : Opens R.space) (i : W ≤ U) (j : W ≤ V), x ∈ W ∧ cut i f = cut j g := by
  obtain ⟨W,hw,i,j,e⟩ := R.space.presheaf.germ_eq x hu hv f g he
  exact ⟨W,i.le,j.le,hw,e⟩

theorem local_division {f : Sections R.space U} {g : Sections R.space V}
    (hu : x ∈ U) (hv : x ∈ V) (hd : germAt R hu f ∣ germAt R hv g) :
    ∃ (W : Opens R.space) (i : W ≤ U) (j : W ≤ V), x ∈ W ∧ cut i f ∣ cut j g := by
  obtain ⟨a,e⟩ := hd
  obtain ⟨D,hD,b,rfl⟩ := R.space.presheaf.exists_germ_eq a
  let i : U ⊓ D ≤ U := inf_le_left
  let k : U ⊓ D ≤ D := inf_le_right
  have h : x ∈ U ⊓ D := ⟨hu,hD⟩
  have he : germAt R hv g = germAt R h (cut i f * cut k b) := by
    rw [map_mul,germ_cut,germ_cut]; exact e
  obtain ⟨W,j,l,hw,eq⟩ := equal_near _ _ hv h he
  refine ⟨W,l.trans i,j,hw,cut l (cut k b),?_⟩
  rw [eq,map_mul,cut_cut i]

theorem dvd_near {f : Sections R.space U} {g : Sections R.space V}
    (hu : x ∈ U) (hv : x ∈ V) (hd : germAt R hu f ∣ germAt R hv g) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, ∀ hz : y ∈ V, germAt R hy f ∣ germAt R hz g := by
  obtain ⟨W,i,j,hw,he⟩ := local_division hu hv hd
  filter_upwards [W.isOpen.mem_nhds hw] with y h
  intro _ _
  have e := map_dvd (germAt R h) he
  rwa [germ_cut,germ_cut] at e

end LocalEquation

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
