module

public import ANNSUedaBridge.FormalPullTransfer
public import ANNSUedaBridge.FormalPullComparison

/-! # ANNS IV.7.4. Local data for a compatible isomorphism of thickenings. -/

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

/-- Local realization of both directions by ambient holomorphic maps.
The same representatives must work throughout a neighborhood on the center. -/
def LocallyRealized (e : C ≃ₜ D) (n : ℕ)
    (l : ∀ p : C, PointRing (E := ℂ × ℂ) D n (e p) ≃+* PointRing (E := ℂ × ℂ) C n p) :=
  ∀ p : C, ∃ (f : X → Y) (g : Y → X), ∀ᶠ q in 𝓝 p,
    ∃ (F : PointMap q (e q)) (G : PointMap (e q) q),
      F.f = f ∧ G.f = g ∧ (∀ z, F.jet n z = l q z) ∧ (∀ z, G.jet n z = (l q).symm z)

/-- Compatible isomorphisms of all thickened stalks supplied with local lifts.
See `TowerIso.sections` and `TowerIso.completion` for descent to all opens. -/
structure TowerIso (C : Set X) (D : Set Y) where
  base : C ≃ₜ D
  atPoint : ∀ n (p : C), PointRing (E := ℂ × ℂ) D n (base p) ≃+*
    PointRing (E := ℂ × ℂ) C n p
  natural : ∀ m n (h : m ≤ n) p z,
    pointTruncate C h p (atPoint n p z) =
      atPoint m p (pointTruncate D h (base p) z)
  local_maps : ∀ n, LocallyRealized base n (atPoint n)

namespace TowerIso
variable (T : TowerIso C D)

def pre (V : Opens D) : Opens C := ⟨T.base ⁻¹' V,T.base.continuous.isOpen_preimage _ V.isOpen⟩

def index (V : Opens D) : T.pre V ≃ₜ V :=
  T.base.subtype (fun _ => Iff.rfl)

theorem at_value (n : ℕ) (p : C) (s : PointRing (E := ℂ × ℂ) D n (T.base p)) :
    pointValue C n p (T.atPoint n p s) = pointValue D n (T.base p) s := by
  obtain ⟨_,_,h⟩ := T.local_maps n p
  obtain ⟨F,_,_,_,hf,_⟩ := h.self_of_nhds
  rw [← hf]
  exact F.values n s

end TowerIso

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
