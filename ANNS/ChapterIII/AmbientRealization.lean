module

public import ANNS.ChapterIII.WindowPullback
public import ANNS.ChapterIII.WindowClasses
public import ANNS.ChapterIII.LocalAmbientMap

/-! # ANNS III.2.34. Mini-Exercise III.2.34. Germ identity and local realization of every morphism -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open LocalComparison

variable (J : DefiningIdeal R) (K : DefiningIdeal T) (f : J.object ⟶ K.object)
    (F : R.restrict U ⟶ T)

/-- The full conclusion on an ambient neighbourhood, with both kinds of ideal membership. -/
structure Realizes : Prop where
  commutes : (incl J U ≫ f) ≫ K.inclusionMap = inside J U ≫ F
  underlying : ∀ p : J.pre U, K.j (f.val.base p.val) = F.val.base ((inside J U).val.base p)
  all_germs : ∀ (p : J.pre U) (z : LocalRing T (K.j (f.val.base p.val))),
    f.val.stalkMap p.val (K.germRestrict (f.val.base p.val) z) =
      quotientClass J p (F.val.stalkMap ((inside J U).val.base p)
        (transport (T := T) (underlying p) z))
  pulls : PullsOn J K F
  pulls_germs : ∀ x : U, ∀ z ∈ K.atPoint (F.val.base x),
    down U x (F.val.stalkMap x z) ∈ J.atPoint x.val
  unique : ∀ g : source J U ⟶ K.object, g ≫ K.inclusionMap = inside J U ≫ F →
    g = incl J U ≫ f

theorem realizes_iff :
    Realizes J K f F ↔ (incl J U ≫ f) ≫ K.inclusionMap = inside J U ≫ F := by
  refine ⟨Realizes.commutes,fun e ↦ ?_⟩
  have hu (g : source J U ⟶ K.object) (hg : g ≫ K.inclusionMap = inside J U ≫ F) :
      g = incl J U ≫ f := (cancel_mono K.inclusionMap).mp (hg.trans e.symm)
  have hp := (inducesOn_iff J K F).mpr ⟨_,e,hu⟩
  exact ⟨e,fun p ↦ congrArg (fun a : source J U ⟶ T ↦ a.val.base p) e,
    germ_formula J K f F e,hp,(pullsOn_germs J K F).mp hp,hu⟩

theorem realization (h : Modeled R) (L : DefiningIdeal (model Δ))
    (g : J.object ⟶ L.object) (p : J.base) :
    ∃ V : Opens R.space, p.val ∈ V ∧ ∃ G : R.restrict V ⟶ model Δ, Realizes J L g G := by
  obtain ⟨V,hv,G,e⟩ := extend J h (g ≫ L.inclusionMap) p
  exact ⟨V,hv,G,(realizes_iff J L g G).mpr ((Category.assoc _ _ _).trans e)⟩

theorem mini_exercise_2_34 (I : DefiningIdeal (model Ω)) (L : DefiningIdeal (model Δ))
    (g : I.object ⟶ L.object) (p : I.base) :
    ∃ V : Opens (model Ω).space, p.val ∈ V ∧
      ∃ G : (model Ω).restrict V ⟶ model Δ, Realizes I L g G :=
  realization I (domain Ω).modeled L g p

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
