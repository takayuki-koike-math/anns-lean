module

public import ANNS.ChapterIII.SpaceVanishingIdeal

/-! # ANNS III.2.37. Vanishing depends only on the set germ, and is compatible with every pullback -/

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

theorem value_res (i : V ≤ U) (s : Sections R.space U) (p : V) :
    R.value p (R.space.presheaf.map (homOfLE i).op s) =
      R.value (U := U) ⟨p.val,i p.property⟩ s :=
  congrArg (R.germValue p.val) (germAt_res i p.property s)

theorem vanishing_le (h : ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ A) :
    (vanishing R A).atPoint x ≤ (vanishing R B).atPoint x := by
  intro z hz
  obtain ⟨U,hx,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
  apply (vanishing_germ hx s).mpr
  filter_upwards [h,(vanishing_germ hx s).mp hz] with y hy hh hv heb
  exact hh hv (hy heb)

theorem vanishing_congr (h : A =ᶠ[𝓝 x] B) :
    (vanishing R A).atPoint x = (vanishing R B).atPoint x :=
  le_antisymm (vanishing_le (h.mono fun _ hy ↦ hy.mpr))
    (vanishing_le (h.mono fun _ hy ↦ hy.mp))

theorem vanishing_pull {E : Set T.space} (f : R ⟶ T) (hf : Set.MapsTo f.val.base A E) :
    (vanishing R A).Pulls (vanishing T E) f := by
  intro W s hs
  exact (vanishing_iff _).mpr fun y hy ↦ (LocRingSpC.remark_3_95 f y s).trans
    ((vanishing_iff s).mp hs _ (hf hy))

theorem supported (J : DefiningIdeal R) (p : R.space) :
    J.atPoint p ≤ (vanishing R J.support).atPoint p := by
  intro z hz
  obtain ⟨V,hp,s,hs,rfl⟩ := (J.mem_atPoint z).mp hz
  exact (vanishing R J.support).germ_mem hp ((vanishing_iff s).mpr
    fun y hy ↦ J.mem_support_iff.mp hy V y.property s hs)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
