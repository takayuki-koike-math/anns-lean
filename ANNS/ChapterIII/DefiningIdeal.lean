module

public import ANNS.ChapterIII.ManifoldIdealStalk
public import ANNS.ChapterIII.RestrictionCoherent

/-! # ANNS III.2.28. An ideal sheaf, with its actual section ideals and stalk ideals -/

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

/-- An arbitrary sheaf of ideals. Coherence will be used for analytic support,
but is unnecessary for the quotient construction. -/
structure DefiningIdeal (R : LocRingSpC) where
  sub : (SheafOfModules.unit (structureSheaf R)).Submodule

namespace DefiningIdeal

variable (J : DefiningIdeal R)

abbrev asModule := J.sub.toSheafOfModules

abbrev IsCoherent := Coherent J.asModule

def onOpen (U : Opens R.space) : Ideal (Sections R.space U) where
  carrier := {s | s ∈ J.sub.obj (op U)}
  zero_mem' := (J.sub.obj (op U)).zero_mem
  add_mem' h k := (J.sub.obj (op U)).add_mem h k
  smul_mem' c _ h := (J.sub.obj (op U)).smul_mem c h

theorem res_mem (i : V ⟶ U) {s : Sections R.space U} (hs : s ∈ J.onOpen U) :
    R.space.presheaf.map i.op s ∈ J.onOpen V :=
  J.sub.map i.op hs

def inclusion (x : R.space) :
    fiber J.asModule x →ₗ[ringAt (structureSheaf R) x] ringAt (structureSheaf R) x :=
  (unitStalk (structureSheaf R) x).symm.toLinearMap.comp
    (stalkMap (X := R.space.toTopCat) (structureSheaf R) x J.sub.ι).hom

theorem inclusion_germ (hx : x ∈ U) (s : Sec J.asModule U) :
    J.inclusion x (germ J.asModule hx s) = germR (structureSheaf R) hx s.val :=
  (congrArg (unitStalk (structureSheaf R) x).symm
    (stalkMap_germ (X := R.space.toTopCat) (structureSheaf R) x J.sub.ι U hx s)).trans
      (unitStalk_germ hx _)

def atPoint (x : R.space) : Ideal (LocalRing R x) :=
  Ideal.comap (forgetStalk R x).toRingHom (LinearMap.range (J.inclusion x))

theorem mem_atPoint (z : LocalRing R x) :
    z ∈ J.atPoint x ↔ ∃ (U : Opens R.space) (hx : x ∈ U) (s : Sections R.space U),
      s ∈ J.onOpen U ∧ R.space.presheaf.germ U x hx s = z := by
  change (forgetStalk R x) z ∈ LinearMap.range (J.inclusion x) ↔ _
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨U,_,h,s,rfl⟩ := smaller (M := J.asModule)
      (show x ∈ (⊤ : Opens R.space) from trivial) w
    refine ⟨U,h,s.val,s.property,(forgetStalk R x).injective ?_⟩
    rw [forgetStalk_germ,← hw,J.inclusion_germ]
  · rintro ⟨U,h,s,hs,rfl⟩
    rw [forgetStalk_germ]
    exact ⟨germ J.asModule h ⟨s,hs⟩,J.inclusion_germ h _⟩

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
