module

public import ANNS.ChapterII.FreeExactLifts

/-! # ANNS II.3.103, II.3.108. Over a common neighborhood, lifted bases form a basis of the middle sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

open Family
variable {C : ShortComplex (Modules.Mod X)} {K : Type u}
variable (p : FrameGerms.Data C.X₁ U I) (q : FrameGerms.Data C.X₃ V K)
    (k : D ≤ V) (b : K → sec C.X₂ D)
    (hb : ∀ i, C.g.val.app (op D) (b i) = resM k (q.v i))

theorem vector_eq (p : FrameGerms.Data M U I) (hx : x ∈ U) :
    (fun i ↦ germ M hx (p.v i)) = ⇑(p.atPoint x hx) :=
  funext fun i ↦ (p.agree x hx i).symm

theorem frame_generates (p : FrameGerms.Data M U I) : Generates p.v := by
  intro y hy
  rw [vector_eq p hy]
  exact (p.atPoint y hy).span_eq

include hb in
theorem independent (h : C.ShortExact) (hx : x ∈ U ⊓ D) :
    LinearIndependent (X.presheaf.stalk x)
      (fun i ↦ germ C.X₂ hx (combined C.f p.v b i)) := by
  rw [germ_combined,vector_eq p hx.1]
  obtain ⟨hi,he,_⟩ := (TensorStalk.shortExact_iff _).mp h x
  apply Algebra.independent _ (pointMap x C.g) _ _ hi he
    (p.atPoint x hx.1).linearIndependent (p.atPoint x hx.1).span_eq
  rw [germ_lift q.v k b hb,vector_eq q (k hx.2)]
  exact (q.atPoint x (k hx.2)).linearIndependent

def basis (h : C.ShortExact) : FrameGerms.Data C.X₂ (U ⊓ D) (I ⊕ K) where
  v := combined C.f p.v b
  atPoint y hy := Module.Basis.mk (independent p q k b hb h hy)
    (le_of_eq (generates p.v q.v k b hb h.exact
      (frame_generates p) (frame_generates q) y hy).symm)
  agree _ _ _ := Module.Basis.mk_apply _ _ _

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
