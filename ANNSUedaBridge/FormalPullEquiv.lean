module

public import ANNSUedaBridge.FormalPullPoint
public import UedaTypeLinearization.Formal.ZeroJet

/-! # ANNS IV.7.4. A local biholomorphism of pairs induces compatible isomorphisms of jets. -/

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
  {C : Set X} 

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  {D : Set Y}
namespace Infinitesimal
variable {x : C} {y : D} {m n : ℕ}
namespace PointMap
variable (F : PointMap x y)

theorem of_representative {s : Stalk y.val} {g : Y → ℂ}
    (hg : (g : Filter.Germ (𝓝ˢ ({y.val} : Set Y)) ℂ) = s.val) :
    ((g ∘ F.f : X → ℂ) : Filter.Germ (𝓝ˢ ({x.val} : Set X)) ℂ) = (F.pull s).val := by
  change _ = F.onFunctions s.val
  rw [← hg]
  rfl

theorem cancel (G : PointMap y x) (h : G.f ∘ F.f =ᶠ[𝓝 x.val] id) (s : Stalk x.val) :
    F.pull (G.pull s) = s := by
  obtain ⟨g,hg,_⟩ := s.property
  apply Subtype.ext
  rw [← F.of_representative (G.of_representative hg),← hg]
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [h] with p hp
  exact congrArg g hp

theorem inverse (G : PointMap y x) (h : G.f ∘ F.f =ᶠ[𝓝 x.val] id)
    (n : ℕ) (s : PointRing (E := ℂ × ℂ) C n x) : F.jet n (G.jet n s) = s := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [G.jet_mk,F.jet_mk,F.cancel G h]

def equiv (G : PointMap y x) (h : G.f ∘ F.f =ᶠ[𝓝 x.val] id)
    (k : F.f ∘ G.f =ᶠ[𝓝 y.val] id) (n : ℕ) :
    PointRing (E := ℂ × ℂ) D n y ≃+* PointRing (E := ℂ × ℂ) C n x where
  toFun := F.jet n
  invFun := G.jet n
  left_inv := G.inverse F k n
  right_inv := F.inverse G h n
  map_add' := map_add (F.jet n)
  map_mul' := map_mul (F.jet n)

theorem natural (h : m ≤ n) (s : PointRing (E := ℂ × ℂ) D n y) :
    pointTruncate C h x (F.jet n s) = F.jet m (pointTruncate D h y s) := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective s
  rfl

theorem values (n : ℕ) (s : PointRing (E := ℂ × ℂ) D n y) :
    pointValue C n x (F.jet n s) = pointValue D n y s := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨g,hg,hf⟩ := v.property
  have hv : v = HolomorphicAlong.ofFun 𝓘(ℂ,ℂ × ℂ) g hf := Subtype.ext hg.symm
  rw [hv]
  change g (F.f x.val) = g y.val
  rw [F.fixed]

end PointMap

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
