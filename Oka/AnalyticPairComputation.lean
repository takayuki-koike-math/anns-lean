module

public import Oka.AnalyticPairStalk

/-! Evaluating a product germ at a nearby test point by means of any two lifted sets of coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPair
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm AnalyticEvaluation ProductGerm Cartesian AnalyticChart
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {D : Functions Z} {H : Functions W}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {T : Thickening R A}
variable {d : ℂ →+* Coeff R ⊤}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : TopCat.of X ⟶ TopCat.of Z}
variable {l : Grauert.Map A B f} {r : Grauert.Map A D g}
variable (b : Atlas B) (c : Atlas D)
variable (m : Layers.Lift T (unthick B) l) (n : Layers.Lift T (unthick D) r)
variable {a : Atlas A} {h : Atlas H} {j : X → W}
variable {ν : ∀ x : X, baseStalk H (j x) →+* stalk R x}
variable {I J : Type} [Fintype I] [Fintype J]
variable {u : Y → I → ℂ} {v : Z → J → ℂ} {s : W → I → ℂ} {t : W → J → ℂ}
variable {F : (I → ℂ) × (J → ℂ) → ℂ}

theorem compute (a : Atlas A) {θ : P b c (f x) (g x) →+* stalk R x}
    (k : Extends b c m n x θ) (e : Preserves m d b.scalars)
    (l : ∀ r, StalkRing.eval T x (ν x r) = StalkRing.eval (unthick H) (j x) r)
    (p : ∀ w, ν x (scalar h (j x) w) = global R x (d w))
    (i : Matches T m ν u s x) (o : Matches T n ν v t x)
    (hF : AnalyticAt ℂ F (u (f x),v (g x))) :
    θ (value (product b c) (f x,g x) (F ∘ Cartesian.pair u v)) =
      ν x (value H (j x) (fun w => F (s w,t w))) := by
  let _ := StalkRing.ring T x
  let _ := StalkRing.isLocal T a x
  let _ := StalkRing.noetherian T a x
  obtain ⟨hu,hs,es,hs'⟩ := i
  obtain ⟨hv,ht,et,ht'⟩ := o
  have hp : Hol (product b c) (f x,g x) (F ∘ Cartesian.pair u v) :=
    AnalyticEvaluation.compose (Cartesian.atlas b c)
      (vector_pair (pull_vector (fstMap b c) (x := (f x,g x)) hu)
        (pull_vector (sndMap b c) (x := (f x,g x)) hv)) hF
  have hq := AnalyticEvaluation.compose h (vector_pair hs ht)
    (show AnalyticAt ℂ F (s (j x),t (j x)) from by rw [← es,← et]; exact hF)
  have hν : Based (StalkRing.eval T x) (ν x) := l
  exact AnalyticEvaluation.evaluate b c (θ := θ) (α := pullAt m x) (β := pullAt n x)
    h (fun w => (e x w).trans (p w).symm) hν.local_mem (maximal_proper T x)
    hu hv hs ht es et hs' ht' hF (rep_value hp) (rep_value hq) k.1 k.2
end Oka.Grauert.AnalyticPair
