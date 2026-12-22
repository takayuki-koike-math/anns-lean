module

public import ANNSUedaBridge.FormalPullTower

/-! # ANNS IV.7.4. Isomorphisms on sections on arbitrary open subsets of the center. -/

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

def pull (V : Opens D) (n : ℕ) :
    Section (E := ℂ × ℂ) D n V →+* Section (E := ℂ × ℂ) C n (T.pre V) where
  toFun s := ⟨fun p => T.atPoint n p.val (s.val (T.index V p)),by
    refine transfer (Homeomorph.refl (T.pre V)) (T.index V) s
      (fun p => T.atPoint n p.val (s.val (T.index V p))) ?_
    intro p
    obtain ⟨f,_,h⟩ := T.local_maps n p.val
    refine ⟨f,?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually h] with q hq
    obtain ⟨F,_,he,_,hf,_⟩ := hq
    exact ⟨F,he,hf _⟩⟩
  map_zero' := by
    apply Subtype.ext
    funext p
    exact map_zero (T.atPoint n p.val)
  map_one' := by
    apply Subtype.ext
    funext p
    exact map_one (T.atPoint n p.val)
  map_add' a b := by
    apply Subtype.ext
    funext p
    exact map_add (T.atPoint n p.val) (a.val (T.index V p)) (b.val (T.index V p))
  map_mul' a b := by
    apply Subtype.ext
    funext p
    exact map_mul (T.atPoint n p.val) (a.val (T.index V p)) (b.val (T.index V p))

theorem pull_apply (V : Opens D) (n : ℕ) (s : Section (E := ℂ × ℂ) D n V) (p : T.pre V) :
    (T.pull V n s).val p = T.atPoint n p.val (s.val (T.index V p)) := rfl

theorem injective (V : Opens D) (n : ℕ) : Injective (T.pull V n) := by
  intro s t he
  apply Subtype.ext
  funext p
  obtain ⟨q,rfl⟩ := (T.index V).surjective p
  apply (T.atPoint n q.val).injective
  rw [← T.pull_apply,← T.pull_apply,he]

theorem surjective (V : Opens D) (n : ℕ) : Surjective (T.pull V n) := by
  intro a
  let e := Equiv.piCongrLeft (fun p : V => PointRing (E := ℂ × ℂ) D n p.val)
    (T.index V).toEquiv
  let b := e (fun p => (T.atPoint n p.val).symm (a.val p))
  have hb (p : T.pre V) : b (T.index V p) = (T.atPoint n p.val).symm (a.val p) := by
    have he := congrFun (e.symm_apply_apply (fun q => (T.atPoint n q.val).symm (a.val q))) p
    exact he
  have ht : (localPredicate (E := ℂ × ℂ) D n).pred b := by
    apply transfer (T.index V) id a
    intro p
    obtain ⟨_,g,h⟩ := T.local_maps n p.val
    refine ⟨g,?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually h] with q hq
    obtain ⟨_,G,_,he,_,hg⟩ := hq
    exact ⟨G,he,(hg (a.val q)).trans (hb q).symm⟩
  refine ⟨⟨b,ht⟩,?_⟩
  apply Subtype.ext
  funext p
  change T.atPoint n p.val (b (T.index V p)) = a.val p
  rw [hb,RingEquiv.apply_symm_apply]

def sections (V : Opens D) (n : ℕ) :
    Section (E := ℂ × ℂ) D n V ≃+* Section (E := ℂ × ℂ) C n (T.pre V) :=
  RingEquiv.ofBijective (T.pull V n) ⟨T.injective V n,T.surjective V n⟩

end TowerIso

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
