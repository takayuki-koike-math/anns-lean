module

public import Oka.AnalyticEvaluationProduct
public import Oka.AnalyticEvaluationRealization
public import Oka.ProductGermSeparated

/-! Every analytic expression on a product, evaluated in a common ambient presentation, represents the prescribed finite-order map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm ProductGerm Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {H : Functions Z}
variable {x : X} {y : Y} {z : Z}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {u : X → V} {v : Y → W} {s : Z → V} {t : Z → W}
variable (a : Atlas A) (b : Atlas B)
variable {C : Type} [CommRing C] {K : Ideal C}
variable {α : baseStalk A x →+* C} {β : baseStalk B y →+* C} {γ : baseStalk H z →+* C}

theorem order [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (d : Atlas H) (e : ∀ w, α (scalar a x w) = γ (scalar d z w))
    (k : ∀ r ∈ maximalAt H z, γ r ∈ K)
    (hu : VectorHol A x u) (hv : VectorHol B y v)
    (hs : VectorHol H z s) (ht : VectorHol H z t)
    (es : u x = s z) (et : v y = t z)
    (hs' : Agree α γ u s) (ht' : Agree β γ v t)
    {F : V × W → ℂ} (hF : AnalyticAt ℂ F (u x, v y))
    {p : P a b x y} {q : baseStalk H z}
    (hp : Rep (product a b) p (fun w => F (u w.1,v w.2)))
    (hq : Rep H q (fun w => F (s w,t w)))
    (n : ℕ) (θ : P a b x y →+* C ⧸ (K ^ n))
    (l : ∀ r, θ (fst a b x y r) = Ideal.Quotient.mk (K ^ n) (α r))
    (r : ∀ m, θ (snd a b x y m) = Ideal.Quotient.mk (K ^ n) (β m)) :
    θ p = Ideal.Quotient.mk (K ^ n) (γ q) := by
  let π := Ideal.Quotient.mk (K ^ n)
  have h := pair_agree a b (α := π.comp α) (β := π.comp β) l r hu hv hs ht
    (hs'.comp π) (ht'.comp π)
  have c := pair_scalar a b d (α := π.comp α) (γ := π.comp γ) l (fun w => congrArg π (e w))
  exact artin (Cartesian.atlas a b) d c (fun m hm => Ideal.mem_map_of_mem π (k m hm))
    (vector_pair (pull_vector (fstMap a b) (x := (x,y)) hu)
      (pull_vector (sndMap a b) (x := (x,y)) hv))
    (vector_pair hs ht) (Prod.ext es et) h (nilpotent K n) hF hp hq

theorem evaluate [IsLocalRing C] [IsNoetherianRing C]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (d : Atlas H) (e : ∀ w, α (scalar a x w) = γ (scalar d z w))
    (k : ∀ r ∈ maximalAt H z, γ r ∈ K) (hk : K ≠ ⊤)
    (hu : VectorHol A x u) (hv : VectorHol B y v)
    (hs : VectorHol H z s) (ht : VectorHol H z t)
    (es : u x = s z) (et : v y = t z)
    (hs' : Agree α γ u s) (ht' : Agree β γ v t)
    {F : V × W → ℂ} (hF : AnalyticAt ℂ F (u x, v y))
    {p : P a b x y} {q : baseStalk H z}
    (hp : Rep (product a b) p (fun w => F (u w.1,v w.2)))
    (hq : Rep H q (fun w => F (s w,t w)))
    {θ : P a b x y →+* C}
    (l : ∀ r, θ (fst a b x y r) = α r) (r : ∀ m, θ (snd a b x y m) = β m) :
    θ p = γ q := by
  apply separate hk
  intro n
  let π := Ideal.Quotient.mk (K ^ n)
  exact order a b d e k hu hv hs ht es et hs' ht' hF hp hq n (π.comp θ)
    (fun m => congrArg π (l m)) (fun m => congrArg π (r m))
end Oka.Grauert.AnalyticEvaluation
