module

public import ANNSUedaBridge.FormalSpaceCategory

/-! # ANNS IV.2.18. The intrinsic vanishing ideal under an inducing map of complex locally ringed spaces -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace Intrinsic
open JetStage


variable {S T : LocRingSpC}

theorem vanish_range (f : S ⟶ R) (e : Topology.IsInducing f.val.base) (p : S.space)
    (a : LocalRing R (f.val.base p)) :
    f.val.stalkMap p a ∈ (ideal S).atPoint p ↔
      a ∈ (vanishing R (range f.val.base)).atPoint (f.val.base p) := by
  obtain ⟨B,b,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  let D := (Opens.map f.val.base).obj B
  change pullAt (x:=p) f rfl (germAt R b s) ∈ _ ↔ germAt R b s ∈ _
  rw [pullAt_germ,ideal,vanishing_germ,vanishing_germ]
  have u : (∀ᶠ y : R.space in 𝓝 (f.val.base p), ∀ h : y ∈ B, y ∈ range f.val.base →
      R.value (U:=B) ⟨y,h⟩ s = 0) ↔
      ∀ᶠ y : S.space in 𝓝 p, ∀ h : f.val.base y ∈ B, R.value (U:=B) ⟨f.val.base y,h⟩ s = 0 := by
    change _ ↔ ∀ᶠ y : R.space in Filter.map f.val.base (𝓝 p), ∀ h : y ∈ B, R.value (U:=B) ⟨y,h⟩ s = 0
    rw [e.map_nhds_eq,eventually_nhdsWithin_iff]
    exact ⟨fun h => h.mono fun y hy b v => hy v b,fun h => h.mono fun y hy v b => hy b v⟩
  refine Iff.trans ?_ u.symm
  exact ⟨fun h => h.mono fun y hy v =>
    (LocRingSpC.remark_3_95 f (V:=B) (⟨y,v⟩ : D) s).symm.trans (hy v trivial),
    fun h => h.mono fun y hy v _ =>
      (LocRingSpC.remark_3_95 f (V:=B) (⟨y,v⟩ : D) s).trans (hy v)⟩

end Intrinsic
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
