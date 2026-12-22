module

public import ANNS.ChapterIII.CoordinateDomains
public import ANNS.ChapterIII.SymmetricTriangulation

/-! # Open orbit spaces as complements in symmetric powers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

open ANNS.ChapterIII.SteinCover.Basis.Configuration Dimension

namespace Symmetric

variable {J L : Type} {F : L → Set X} {G : Subgroup (Equiv.Perm J)}
    {V : Opens (J → X)}


def excluded (G : Subgroup (Equiv.Perm J)) (V : Opens (J → X)) : Set (Space G X) :=
  map G '' (V : Set (J → X))ᶜ

theorem exclude_eq (a : Stable G V) :
    map G ⁻¹' excluded G V = (V : Set (J → X))ᶜ := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩ hx
    obtain ⟨π,hπ,rfl⟩ := ((quotient G X).orbit _ _).mp he.symm
    exact hy (a π hπ x hx)
  exact fun h => mem_image_of_mem _ h

theorem live (a : Stable G V) {x : J → X} (hx : x ∈ V) : map G x ∈ (excluded G V)ᶜ := by
  intro h
  have he : x ∈ map G ⁻¹' excluded G V := h
  rw [exclude_eq a] at he
  exact he hx

theorem restriction (a : Stable G V) :
    ∃ e : Orbit G V ≃ₜ ↥(excluded G V)ᶜ,
      ∀ x : V, (e (forget G x)).val = map G x.val := by
  have hq := quotient G X
  let f : C(V, Orbit G V) := ⟨_,(topology G V).continuous⟩
  let g : C(V, ↥(excluded G V)ᶜ) := ⟨fun x => ⟨_,live a x.property⟩,
    (hq.quotient.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hf : Topology.IsQuotientMap f := topology G V
  have hg : Topology.IsQuotientMap g := by
    have ho : IsOpenMap g :=
      (hq.open_map.comp V.isOpen.isOpenMap_subtypeVal).subtype_mk (fun x => live a x.property)
    apply ho.isQuotientMap g.continuous
    intro y
    obtain ⟨x,hx⟩ := hq.quotient.surjective y.val
    have hx' : x ∈ V := by_contra fun hn => y.property ⟨x,hn,hx⟩
    exact ⟨⟨x,hx'⟩,Subtype.ext hx⟩
  have hfg (x y : V) : f x = f y ↔ g x = g y := by
    rw [← Subtype.val_injective.eq_iff (a := g x) (b := g y)]
    exact (a.relabel.orbit _ _).trans (hq.orbit x.val y.val).symm
  let b : Quotient (Setoid.ker f) ≃ₜ Quotient (Setoid.ker g) :=
    Homeomorph.Quotient.congrRight hfg
  let e := hf.homeomorph.symm.trans (b.trans hg.homeomorph)
  refine ⟨e,?_⟩
  intro x
  have he : hf.homeomorph.symm (forget G x) = Quotient.mk _ x :=
    hf.homeomorph.symm_apply_apply (Quotient.mk _ x)
  simp only [e,Homeomorph.trans_apply,he]
  rfl

theorem stable_adjoin (a : Stable G V) {B : Set (Orbit G V)} :
    map G ⁻¹' (map G '' adjoinBoundary V (forget G ⁻¹' B)) =
      adjoinBoundary V (forget G ⁻¹' B) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    by_cases hx : x ∈ V
    · obtain ⟨π,hπ,h⟩ := ((quotient G X).orbit _ _).mp he.symm
      have hy' : y ∈ V := h ▸ a π hπ x hx
      have hf : forget G (⟨x,hx⟩ : V) = forget G (⟨y,hy'⟩ : V) :=
        (a.relabel.orbit _ _).mpr ⟨π,hπ,h⟩
      rw [boundary_test hx,mem_preimage,hf]
      exact (boundary_test hy').mp hy
    exact boundary_ext hx
  exact fun h => mem_image_of_mem _ h

theorem trace_eq (a : Stable G V) {e : Orbit G V ≃ₜ ↥(excluded G V)ᶜ}
    (he : ∀ x : V, (e (forget G x)).val = map G x.val) (B : Set (Orbit G V)) :
    e ⁻¹' (Subtype.val ⁻¹' (map G '' adjoinBoundary V (forget G ⁻¹' B))) = B := by
  ext y
  obtain ⟨x,rfl⟩ := (topology G V).surjective y
  rw [mem_preimage,mem_preimage,he]
  change x.val ∈ map G ⁻¹' (map G '' adjoinBoundary V (forget G ⁻¹' B)) ↔ _
  rw [stable_adjoin a,boundary_test x.property]
  rfl

end Symmetric
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
