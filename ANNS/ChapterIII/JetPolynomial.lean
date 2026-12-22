module

public import ANNS.ChapterIII.JetSmoothRemainder

/-! # ANNS V.4.8. Pluriharmonic coefficients of finite normal polynomials -/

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

/-- An inductive presentation of (366). Both smaller polynomials have the
same upper bound on degree. The second is conjugated after multiplication. -/
inductive Polynomial (i : J) : ℕ → (X → ℂ) → Prop
  | base {v : S → ℂ} (hv : B.atlas.PluriharmonicOn v (P.U i)) :
      Polynomial i 0 (v ∘ P.proj i)
  | branch {k : ℕ} {v : S → ℂ} (hv : B.atlas.PluriharmonicOn v (P.U i))
      {f g : X → ℂ} (hf : Polynomial i k f) (hg : Polynomial i k g) :
      Polynomial i (k+1) (fun y => v (P.proj i y) + P.w i y * f y + conj (P.w i y * g y))

variable {P B}

theorem lift_nice {v : S → ℂ} (hv : B.atlas.PluriharmonicOn v (P.U i)) (hi : z ∈ P.U i) :
    Nice A (v ∘ P.proj i) z.val := by
  obtain ⟨p,q,hp,hq,he⟩ := P.split B i hv
  have e : Nice A (p ∘ P.proj i) z.val := .of_good (P.lift_good B hi (hp _ hi))
  have f : Nice A ((fun t => conj (q t)) ∘ P.proj i) z.val :=
    .of_good (P.lift_good B hi (hq _ hi))
  apply (e.add f.conjugate).congr
  filter_upwards [(P.cont hi).eventually ((P.U i).isOpen.eventually_mem (by rwa [P.here hi]))]
    with y hy
  simp only [Function.comp_apply,he hy,Pi.add_apply,starRingEnd_self_apply]

theorem Polynomial.nice {f : X → ℂ} (h : P.Polynomial B i k f) (hi : z ∈ P.U i) :
    Nice A f z.val := by
  have hw := Nice.of_good (P.good_w hi)
  induction h with
  | base hv => exact lift_nice hv hi
  | branch hv _ _ ih ig =>
    exact ((lift_nice hv hi).add (hw.mul ih)).add (hw.mul ig).conjugate

end Patches

end ANNS.ChapterIII.NormalJet
