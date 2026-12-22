module

public import ANNSUedaBridge.FormalPullCompletion

/-! # ANNS IV.7.4. The actual sheaves of rings of the infinitesimal and formal neighborhoods. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} 

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
namespace Infinitesimal
variable {x : C} {y : D} {m n : ℕ}
namespace TowerIso
variable (T : TowerIso C D)

def baseMap : TopCat.of C ⟶ TopCat.of D := TopCat.ofHom ⟨T.base,T.base.continuous⟩

def jet_presheaf (n : ℕ) : ringPresheaf (E := ℂ × ℂ) D n ≅
    (TopCat.Presheaf.pushforward RingCat T.baseMap).obj
      (ringPresheaf (E := ℂ × ℂ) C n) :=
  NatIso.ofComponents (fun V => (T.sections V.unop n).toRingCatIso) (by
    intro V W i
    apply RingCat.hom_ext
    exact RingHom.ext (fun s => rfl))

def jet_sheaf (n : ℕ) : ringSheaf (E := ℂ × ℂ) D n ≅
    (TopCat.Sheaf.pushforward RingCat T.baseMap).obj
      (ringSheaf (E := ℂ × ℂ) C n) :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of D)) RingCat).preimageIso (T.jet_presheaf n)

def tower (V : Opens D) :
    TowerSection (E := ℂ × ℂ) D V ≃+* TowerSection (E := ℂ × ℂ) C (T.pre V) :=
  (completionSectionEquiv D V).symm.trans
    ((T.completion V).trans (completionSectionEquiv C (T.pre V)))

def completed_presheaf : towerRingPresheaf (E := ℂ × ℂ) D ≅
    (TopCat.Presheaf.pushforward RingCat T.baseMap).obj
      (towerRingPresheaf (E := ℂ × ℂ) C) :=
  NatIso.ofComponents (fun V => (T.tower V.unop).toRingCatIso) (by
    intro V W i
    apply RingCat.hom_ext
    exact RingHom.ext (fun s => rfl))

def completed_sheaf : completionSheaf (E := ℂ × ℂ) D ≅
    (TopCat.Sheaf.pushforward RingCat T.baseMap).obj
      (completionSheaf (E := ℂ × ℂ) C) :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of D)) RingCat).preimageIso T.completed_presheaf

end TowerIso

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
