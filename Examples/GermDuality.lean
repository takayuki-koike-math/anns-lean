import ANNS.ChapterII.StalkHomPairing
import ANNS.ChapterII.FrameGermsChart

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry
open Ringed Ringed.Modules Ringed.Descent Ringed.Descent.Frame
open Twist.LocalCoordinates Ringed.TensorStalk Ringed.InternalHom
open scoped TensorProduct

universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {U : Opens X} {x : X} (h : FiniteLocallyFree M)
include h

-- The target N is arbitrary.
example : stalk (homSheaf M N) x ≃ₗ[X.presheaf.stalk x]
    (stalk M x →ₗ[X.presheaf.stalk x] stalk N x) := StalkHom.homEquiv h N x

example (hx : x ∈ U) (φ : sec (dual M) U) (s : sec M U) :
    StalkHom.dualEquiv h x (germ _ hx φ) (germ M hx s) = germR hx (eval φ le_rfl s) :=
  StalkHom.dualEquiv_germ h hx φ s

example (v : stalk M x) (φ : stalk (dual M) x) :
    StalkHom.ringEquiv x (pointMap x (evaluation M)
      ((tensorEquiv M (dual M) x).symm (v ⊗ₜ[X.presheaf.stalk x] φ))) =
      StalkHom.dualEquiv h x φ v :=
  StalkHom.evaluation_stalk h v φ

-- Conversely, a specified finite family is a frame if its germs are bases.
omit h in
example {I : Type u} [Fintype I] (v : I → sec M U) :
    (∃ e : Chart M U I, e.basis le_rfl = v) ↔
      ∀ x : X, ∀ hx : x ∈ U, ∃ b : Module.Basis I (X.presheaf.stalk x) (stalk M x),
        ∀ i, b i = germ M hx (v i) :=
  FrameGerms.chart_iff v
