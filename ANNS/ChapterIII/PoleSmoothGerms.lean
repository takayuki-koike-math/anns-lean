module

public import ANNS.ChapterIII.PoleObstruction
public import ANNS.ChapterIII.JetOpenWindows
public import ANNS.ChapterIII.StrictCutoff

/-! # ANNS V.4.6. Smoothness on a neighborhood of each adapted window -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
variable {P B}
variable {f g : X → ℂ} {u : J → X → ℂ}

theorem nice_neg (hf : Nice A f x) : Nice A (fun y => -f y) x :=
  fun a ha hx => (hf a ha hx).neg

theorem nice_sub (hf : Nice A f x) (hg : Nice A g x) : Nice A (fun y => f y - g y) x :=
  fun a ha hx => (hf a ha hx).sub (hg a ha hx)

theorem nice_inv (hf : Nice A f x) (h : f x ≠ 0) : Nice A (fun y => (f y)⁻¹) x := by
  intro a ha hx
  apply (hf a ha hx).inv
  rwa [Function.comp_apply,a.e.left_inv hx]

theorem nice_sum {ι : Type} {F : ι → X → ℂ} (L : Finset ι)
    (h : ∀ i ∈ L, Nice A (F i) x) : Nice A (fun y => ∑ i ∈ L, F i y) x := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .of_good (show A.Good (fun _ => (0:ℂ)) x from analyticAt_const)
  | @insert i L hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem near_error (hρ : P.Unitary ρ) (ha : P.Hol a)
    (h : P.Solution B ρ a k u) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ y in 𝓝 z.val, Nice A (residual ρ a u i j) y := by
  filter_upwards [(hρ.good hi hj).near,(ha i j z hi hj).near,
    near_polynomial (h.poly i) hi,near_polynomial (h.poly j) hj] with y hr he hf hg
  exact nice_sub (Nice.of_good he) (nice_sub ((Nice.of_good hr).mul hg) hf)

theorem of_real {r : X → ℝ} (hr : A.RealCAt ∞ r x) :
    Nice A (fun y => (r y : ℂ)) x := by
  intro a ha hx
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp (a.e x) ((realC_iff ha hx).mp hr)

end ANNS.ChapterIII.UedaLevi
