module

public import ANNS.ChapterIII.WindowKernel
public import ANNS.ChapterIII.ScalarGerm

/-! # ANNS III.2.34. Transport of quotient classes along the square of ringed spaces -/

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

def transport {x y : T.space} (e : x = y) (z : LocalRing T x) : LocalRing T y := e ▸ z

theorem stalk_congr {a b : R ⟶ T} (e : a = b) (p : R.space)
    (z : LocalRing T (a.val.base p)) :
    a.val.stalkMap p z = b.val.stalkMap p
      (transport (T := T) (congrArg (fun f : R ⟶ T ↦ f.val.base p) e) z) := by
  subst b
  rfl

variable (J : DefiningIdeal R)

def quotientClass (p : J.pre U) :
    LocalRing (R.restrict U) ((inside J U).val.base p) →+* LocalRing J.object p.val :=
  (down (R := J.object) (J.pre U) p).toRingHom.comp (localMap (inside J U) p)

theorem quotientClass_ker (p : J.pre U) :
    RingHom.ker (quotientClass J p) = idealAt J U ((inside J U).val.base p) := by
  rw [← inside_kernel J U p]
  exact Ideal.ext fun z ↦ map_eq_zero_iff _ (down (R := J.object) (J.pre U) p).injective

variable (K : DefiningIdeal T) (f : J.object ⟶ K.object) (F : R.restrict U ⟶ T)
  (e : (incl J U ≫ f) ≫ K.inclusionMap = inside J U ≫ F)

theorem germ_formula (p : J.pre U) (z : LocalRing T (K.j (f.val.base p.val))) :
    f.val.stalkMap p.val (K.germRestrict (f.val.base p.val) z) =
      quotientClass J p (F.val.stalkMap ((inside J U).val.base p)
        (transport (T := T) (congrArg (fun a : source J U ⟶ T ↦ a.val.base p) e) z)) := by
  have h := stalk_congr e p z
  rw [LocRingSpC.comp_stalk,LocRingSpC.comp_stalk,LocRingSpC.comp_stalk] at h
  let d := down (R := J.object) (J.pre U) p
  refine (d.apply_symm_apply _).symm.trans ?_
  exact congrArg d h

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
