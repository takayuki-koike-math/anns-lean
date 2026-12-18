module

public import ANNS.ChapterIII.DivisorSubmodule
public import ANNS.ChapterII.RankDescentFrame

/-! # ANNS III.2.65. Sheaf gluing and the module structure of O(D) -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

theorem glue (D : Divisor R) : (groups D).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι P a ha
  change ∀ i, O D (P i) at a
  have hac : TopCat.Presheaf.IsCompatible (Fractions.presheaf R) P (fun i ↦ (a i).val) :=
    fun i j ↦ congrArg (fun u : O D (P i ⊓ P j) ↦ u.val) (ha i j)
  obtain ⟨s,hs,hu⟩ := (Fractions.sheaf R).existsUnique_gluing P _ hac
  change M R (iSup P) at s
  have hd : Allows D s := by
    intro p
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp p.property
    have hr : res (le_iSup P i) s = (a i).val := hs i
    have hw : Allows D (res (le_iSup P i) s) := hr.symm ▸ (a i).property
    exact hw ⟨p.val,hi⟩
  refine ⟨⟨s,hd⟩,fun i ↦ Subtype.ext (hs i),?_⟩
  intro t ht
  change O D (iSup P) at t
  exact Subtype.ext (hu t.val fun i ↦ congrArg (fun u : O D (P i) ↦ u.val) (ht i))

def sheaf (D : Divisor R) : Modules.Mod R.space.toRingedSpace := by
  letI (T : (Opens R.space)ᵒᵖ) : Module ((Modules.ring R.space.toRingedSpace).obj.obj T) ((groups D).obj T) :=
    inferInstanceAs (Module (Sections R.space T.unop) (O D T.unop))
  exact ⟨PresheafOfModules.ofPresheaf (groups D) (fun {_ _} i a s ↦ cut_smul i.unop.le a s),
    glue D⟩

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
