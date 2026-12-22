module

public import ANNS.ChapterIII.JetPrimitive

/-! # ANNS V.4.8. Neighborhoods of smoothness of the constructed jet -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
namespace Patches
variable {P B} {v : J → S → ℂ} {u : J → X → ℂ} {f : X → ℂ} {c : J → ℕ → ℕ → S → ℂ}

theorem near_lift {v : S → ℂ} (hv : B.atlas.PluriharmonicOn v (P.U i)) (hi : z ∈ P.U i) :
    ∀ᶠ y in 𝓝 z.val, Nice A (v ∘ P.proj i) y := by
  obtain ⟨p,q,hp,hq,he⟩ := P.split B i hv
  have e := (P.lift_good B hi (hp _ hi)).near
  have f := (P.lift_good B hi (hq _ hi)).near
  have h : ∀ᶠ y in 𝓝 z.val, P.proj i y ∈ P.U i :=
    (P.cont hi).eventually ((P.U i).isOpen.eventually_mem (by rwa [P.here hi]))
  filter_upwards [e,f,h.eventually_nhds] with y a b c
  apply ((Nice.of_good a).add (Nice.of_good b).conjugate).congr
  filter_upwards [c] with y hy
  simp only [Function.comp_apply,he hy,Pi.add_apply,starRingEnd_self_apply]

theorem near_polynomial (h : P.Polynomial B i k f) (hi : z ∈ P.U i) :
    ∀ᶠ y in 𝓝 z.val, Nice A f y := by
  induction h with
  | base hv => exact near_lift hv hi
  | branch hv _ _ ih ig =>
    filter_upwards [near_lift hv hi,(P.good_w hi).near,ih,ig] with y hy hw hf hg
    exact (hy.add ((Nice.of_good hw).mul hf)).add ((Nice.of_good hw).mul hg).conjugate


/-- Over its original window, the polynomial is smooth on an actual
neighborhood, and the retraction has image in that window. -/
theorem smooth_window (h : P.Polynomial B i k f) (hi : z ∈ P.U i) :
    ∀ᶠ y in 𝓝 z.val, y ∈ (P.frame i).domain ∧ P.proj i y ∈ P.U i ∧ Nice A f y :=
  ((P.frame i).domain.isOpen.eventually_mem (P.inside i hi)).and
    (((P.cont hi).eventually ((P.U i).isOpen.eventually_mem (by rwa [P.here hi]))).and
      (near_polynomial h hi))

end Patches

end ANNS.ChapterIII.NormalJet
