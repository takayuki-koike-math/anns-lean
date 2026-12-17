module

public import ANNS.ChapterIII.AtlasMorphism

/-! # ANNS III.2.2. Biholomorphisms are precisely the isomorphisms in LocRingSpC -/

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

structure Biholo (A : Atlas X) (B : Atlas Y) where
  e : X ≃ Y
  hol : A.Regular B e
  inv : B.Regular A e.symm

namespace Biholo

def toHomeomorph (u : A.Biholo B) : X ≃ₜ Y :=
  ⟨u.e,u.hol.continuous,u.inv.continuous⟩

def toIso (u : A.Biholo B) : A.object ≅ B.object where
  hom := morphism u.hol
  inv := morphism u.inv
  hom_inv_id := Functions.morphism_ext (TopCat.ext fun x ↦ u.e.symm_apply_apply x)
  inv_hom_id := Functions.morphism_ext (TopCat.ext fun y ↦ u.e.apply_symm_apply y)

def ofIso (i : A.object ≅ B.object) : A.Biholo B :=
  ⟨Functions.underlyingEquiv i,regular_of_morphism i.hom,regular_of_morphism i.inv⟩

def isoEquiv (A : Atlas X) (B : Atlas Y) : A.Biholo B ≃ (A.object ≅ B.object) where
  toFun := toIso
  invFun := ofIso
  left_inv _ := rfl
  right_inv _ := Iso.ext (Functions.morphism_ext rfl)

def symm (u : A.Biholo B) : B.Biholo A := ⟨u.e.symm,u.inv,u.hol⟩

def trans (u : A.Biholo B) (v : B.Biholo C) : A.Biholo C :=
  ⟨u.e.trans v.e,v.hol.comp u.hol,u.inv.comp v.inv⟩

end Biholo

/-- Change the chosen charts, leaving the entire holomorphic structure unchanged. -/
def Equivalent (A B : Atlas X) : Prop :=
  A.Regular B id ∧ B.Regular A id

theorem equivalent_iff {D : Atlas X} : A.Equivalent D ↔
    ∀ a : Chart X, A.Admits a ↔ D.Admits a := by
  constructor
  · rintro ⟨h,k⟩ a
    constructor
    · exact fun t x hx ↦ ⟨(t x hx).1.comp (k x) (D.mem x) (A.mem x),
        Chart.RegularAt.comp (x := x) (F := id) (h x) (t x hx).2 hx (A.mem x)⟩
    · exact fun t x hx ↦ ⟨(t x hx).1.comp (h x) (A.mem x) (D.mem x),
        Chart.RegularAt.comp (x := x) (F := id) (k x) (t x hx).2 hx (D.mem x)⟩
  · exact fun h ↦ ⟨fun x ↦ ((h _).mpr (D.admits_chart x) x (D.mem x)).1,
      fun x ↦ ((h _).mp (A.admits_chart x) x (A.mem x)).1⟩

theorem Equivalent.good {D : Atlas X} (h : A.Equivalent D) :
    A.Good f x ↔ D.Good f x :=
  ⟨fun hf ↦ hf.comp (h.2 x),fun hf ↦ hf.comp (h.1 x)⟩

def Equivalent.iso {D : Atlas X} (h : A.Equivalent D) : A.object ≅ D.object :=
  Biholo.toIso ⟨Equiv.refl X,h.1,h.2⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
