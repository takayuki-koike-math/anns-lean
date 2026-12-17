module

public import ANNS.ChapterIII.BundleRecovery

/-! # ANNS III.2.12. Holomorphic vector bundles versus locally free sheaves of fixed rank -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

/-- Isomorphism means a holomorphic fiberwise linear map invertible on every
fiber. Its inverse is holomorphic by Presentation.inverse. -/
def Isomorphic (P Q : Object A r) := Nonempty (P.data.Iso Q.data)

theorem isomorphic_iff (P Q : Object A r) :
    Isomorphic P Q ↔ Nonempty (P.sheaf ≅ Q.sheaf) :=
  ⟨fun h ↦ Nonempty.map (P.data.isoEquiv Q.data).symm h,
    fun h ↦ Nonempty.map (P.data.isoEquiv Q.data) h⟩

def isomorphisms (A : Atlas X) (r : ℕ) : Setoid (Object A r) where
  r := Isomorphic
  iseqv := {
    refl P := (isomorphic_iff P P).mpr ⟨CategoryTheory.Iso.refl _⟩
    symm := fun {P Q} h ↦ (isomorphic_iff Q P).mpr
      (Nonempty.map CategoryTheory.Iso.symm ((isomorphic_iff P Q).mp h))
    trans := by
      intro P Q R h k
      obtain ⟨e⟩ := (isomorphic_iff P Q).mp h
      obtain ⟨d⟩ := (isomorphic_iff Q R).mp k
      exact (isomorphic_iff P R).mpr ⟨e ≪≫ d⟩ }

def BundleClasses (A : Atlas X) (r : ℕ) := Quotient (isomorphisms A r)

def bundleClass (P : Object A r) : BundleClasses A r :=
  Quotient.mk (isomorphisms A r) P

theorem bundle_eq (P Q : Object A r) :
    bundleClass P = bundleClass Q ↔ Isomorphic P Q := Quotient.eq

def sections (A : Atlas X) (r : ℕ) :
    BundleClasses A r → RankDescent.Classes (space A.functions) r :=
  Quotient.lift (s := isomorphisms A r) (fun P ↦ RankDescent.ofModule P.rank)
    (fun P Q h ↦ (RankDescent.module_eq _ _).mpr ((isomorphic_iff P Q).mp h))

theorem theorem_2_12 (A : Atlas X) (r : ℕ) : Bijective (sections A r) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro P Q h
    exact (bundle_eq P Q).mpr
      ((isomorphic_iff P Q).mpr ((RankDescent.module_eq P.rank Q.rank).mp h))
  · intro x
    refine Quotient.inductionOn x ?_
    intro M
    exact ⟨bundleClass (Gluing.ofModule M.property),
      (RankDescent.module_eq _ M.property).mpr ⟨(Gluing.sectionIso M.property).symm⟩⟩

def classification (A : Atlas X) (r : ℕ) :
    BundleClasses A r ≃ RankDescent.Classes (space A.functions) r :=
  Equiv.ofBijective _ (theorem_2_12 A r)

theorem classification_apply (P : Object A r) :
    classification A r (bundleClass P) = RankDescent.ofModule P.rank := rfl

theorem classification_symm {M : Modules.Mod (space A.functions)} (h : Modules.Rank M r) :
    (classification A r).symm (RankDescent.ofModule h) = bundleClass (Gluing.ofModule h) := by
  rw [Equiv.symm_apply_eq,classification_apply]
  exact (RankDescent.module_eq _ _).mpr ⟨Gluing.sectionIso h⟩

/-- In the transition-matrix convention of II.3.103. -/
def cocycleClasses (A : Atlas X) (r : ℕ) :
    BundleClasses A r ≃ GeometricDescent.RegularClasses (local_functions A) r :=
  (classification A r).trans (GeometricDescent.modulesEquiv _ _)

theorem cocycleClasses_apply (P : Object A r) :
    cocycleClasses A r (bundleClass P) = GeometricDescent.regularClass (local_functions A)
      ⟨datum P.data.frames.transition,GeometricDescent.Local.regular_cocycle
        (B := A.functions) (local_functions A) P.data.frames.transition⟩ :=
  GeometricDescent.modulesEquiv_apply (local_functions A) P.data.frames

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
