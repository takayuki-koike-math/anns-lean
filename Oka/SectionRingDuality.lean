module

public import Oka.SectionRingAffine
public import Oka.SectionRingFactor
public import Oka.ForsterIntrinsic

/-! Contravariant full faithfulness of global functions for maps into a Stein space admitting a global bound on cotangent dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open Coordinates Forster

theorem bijective_of_closed (i : Y ⟶ space I) (k : ClosedImmersion i)
    (X : AnalyticSpace) : Function.Bijective (fun f : X ⟶ Y => map f) := by
  constructor
  · intro f g e
    have _ := k.mono
    apply (cancel_mono i).mp
    apply (affine_bijective X I).injective
    change map (f ≫ i) = map (g ≫ i)
    rw [map_comp,map_comp]
    exact congrArg (fun a : Obj Y →ₐ[ℂ] Obj X => a.comp (map i)) e
  intro a
  obtain ⟨g,e⟩ := (affine_bijective X I).surjective (a.comp (map i))
  obtain ⟨f,t,_⟩ := factor (euclidean_stein I) k a g e
  exact ⟨f,t.1⟩

theorem bijective (H : IsStein Y.A) (D : CotangentLE Y d) (X : AnalyticSpace) :
    Function.Bijective (fun f : X ⟶ Y => map f) := by
  obtain ⟨i,k⟩ := D.embedding H
  exact bijective_of_closed i k X

def homEquiv (H : IsStein Y.A) (D : CotangentLE Y d) (X : AnalyticSpace) :
    (X ⟶ Y) ≃ (Obj Y →ₐ[ℂ] Obj X) :=
  Equiv.ofBijective _ (bijective H D X)

theorem realizes (H : IsStein Y.A) (D : CotangentLE Y d) (a : Obj Y →ₐ[ℂ] Obj X) :
    ∃! f : X ⟶ Y, map f = a := (bijective H D X).existsUnique a
end Oka.Grauert.AnalyticSpace.SectionRing
