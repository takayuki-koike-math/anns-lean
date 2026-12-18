module

public import ANNS.ChapterIII.TotalEquiv

/-! # ANNS III.2.64. Restriction of meromorphic functions on an open set to a manifold mapping into it by an open immersion -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
  {O : Opens T.space} (hi : ∀ p : R.space, i.val.base p ∈ O)

def raw (f : M T O) (p : (⊤ : Opens R.space)) : Q R p.val :=
  totalEquiv (openStalk i p.val) (atPoint T (U := O) ⟨_,hi p.val⟩ f)

theorem pull_image {D : Opens T.space} (s : Sections T.space D)
    (p : (Opens.map i.val.base).obj D) :
    totalEquiv (openStalk i p.val) (imageAt T (U := D) ⟨i.val.base p.val,p.property⟩ s) =
      imageAt R p (i.val.c.app (op D) s) := by
  refine (total_embed _ _).trans ?_
  exact congrArg (embed _) (PresheafedSpace.stalkMap_germ_apply i.val.toHom D p.val p.property s)

theorem pull_reg {D : Opens T.space} {s : Sections T.space D} (hs : Regular T s) :
    Regular R (U := (Opens.map i.val.base).obj D) (i.val.c.app (op D) s) := by
  intro p
  change germAt R p.property _ ∈ _
  rw [← invertible_iff]
  change IsUnit (imageAt R p (i.val.c.app (op D) s))
  rw [← pull_image i]
  exact (invertible_iff.mpr (hs ⟨_,p.property⟩)).map _

theorem raw_meromorphic (f : M T O) : raw i hi f ∈ ring R ⊤ := by
  intro x
  obtain ⟨D,hx,j,a,b,hb,he⟩ := local_rep f ⟨_,hi x.val⟩
  let E := (Opens.map i.val.base).obj D
  refine ⟨E,hx,homOfLE le_top,i.val.c.app (op D) a,i.val.c.app (op D) b,
    pull_reg i hb,fun p ↦ ?_⟩
  change totalEquiv (openStalk i p.val) (f.val ⟨_,hi p.val⟩) * imageAt R p _ = imageAt R p _
  rw [← pull_image i b,← pull_image i a,← map_mul]
  exact congrArg (totalEquiv (openStalk i p.val)) (he ⟨i.val.base p.val,p.property⟩)

def pullM : M T O →+* M R ⊤ where
  toFun f := ⟨raw i hi f,raw_meromorphic i hi f⟩
  map_one' := ext fun p ↦ map_one (totalEquiv (openStalk i p.val))
  map_zero' := ext fun p ↦ map_zero (totalEquiv (openStalk i p.val))
  map_add' _ _ := ext fun p ↦ map_add (totalEquiv (openStalk i p.val)) _ _
  map_mul' _ _ := ext fun p ↦ map_mul (totalEquiv (openStalk i p.val)) _ _

def pullUnit : (M T O)ˣ →* (M R ⊤)ˣ := Units.map (pullM i hi).toMonoidHom

theorem pull_at (f : (M T O)ˣ) (x : R.space) :
    atUnit R (U := ⊤) ⟨x,trivial⟩ (pullUnit i hi f) =
      unitTransport (openStalk i x) (atUnit T (U := O) ⟨_,hi x⟩ f) := rfl

theorem holomorphic_pull (f : M T O) :
    Holomorphic (pullM i hi f) ↔ ∀ x : R.space, f.val ⟨_,hi x⟩ ∈ range (embed _) := by
  rw [holomorphic_iff]
  exact ⟨fun he x ↦ (hol_transport (openStalk i x) _).mp (he ⟨x,trivial⟩),
    fun he p ↦ (hol_transport (openStalk i p.val) _).mpr (he p.val)⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
