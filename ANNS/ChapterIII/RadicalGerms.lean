module

public import ANNS.ChapterIII.AnalyticZeroSet

/-! # ANNS III.2.27. The full vanishing ideal in a local ring is radical -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

theorem germ_vanish_iff (s : A.Ring U) (hx : x ∈ U) :
    A.object.space.presheaf.germ U x hx s ∈ A.idealStalk S x ↔
      ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U),
        ∀ y : V, y.val ∈ S → s.val ⟨y,i y.property⟩ = 0 := by
  rw [mem_idealStalk]
  constructor
  · rintro ⟨W,hw,t,ht,he⟩
    obtain ⟨V,hv,j,i,eq⟩ := A.object.space.presheaf.germ_eq x hw hx _ _ he
    refine ⟨V,hv,i.le,fun y hy ↦ ?_⟩
    exact (congrArg (fun v : A.Ring V ↦ v.val y) eq.symm).trans (ht ⟨y,j.le y.property⟩ hy)
  · rintro ⟨V,hv,i,h⟩
    exact ⟨V,hv,A.object.space.presheaf.map (homOfLE i).op s,h,
      A.object.space.presheaf.germ_res_apply (homOfLE i) x hv s⟩

theorem radical_stalk (A : Atlas X) (S : Set X) (x : X) :
    (A.idealStalk S x).IsRadical := by
  intro z hz
  obtain ⟨m,hm⟩ := hz
  obtain ⟨U,hx,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  have he : A.object.space.presheaf.germ U x hx (s^m) ∈ A.idealStalk S x := by
    rwa [show A.object.space.presheaf.germ U x hx (s^m) =
      (A.object.space.presheaf.germ U x hx s)^m from
      map_pow (A.object.space.presheaf.germ U x hx).hom s m]
  obtain ⟨V,hv,i,h⟩ := (germ_vanish_iff (A := A) (S := S) (s^m) hx).mp he
  refine (germ_vanish_iff (A := A) _ hx).mpr ⟨V,hv,i,?_⟩
  intro y hy
  have h0 : (s : A.Ring U).val ⟨y,i y.property⟩ ^ m = 0 := h y hy
  exact eq_zero_of_pow_eq_zero h0

theorem idealStalk_proper (A : Atlas X) (hx : x ∈ S) :
    A.idealStalk S x ≠ ⊤ := by
  rw [Ne,Ideal.eq_top_iff_one,mem_idealStalk]
  rintro ⟨U,h,s,hs,he⟩
  have eq : A.object.germValue x (A.object.space.presheaf.germ U x h s) = 0 :=
    (value s ⟨x,h⟩).trans (hs ⟨x,h⟩ hx)
  rw [he,map_one] at eq
  exact one_ne_zero eq

theorem analytic_ideal_support (h : A.AnalyticSubset S) :
    A.idealStalk S x ≠ ⊤ ↔ x ∈ S :=
  ⟨fun hi ↦ by_contra fun hx ↦ hi (A.idealStalk_off h.closed hx),A.idealStalk_proper⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
