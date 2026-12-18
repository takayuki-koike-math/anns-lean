module

public import Oka.AnalyticEvaluationOrder

/-! Existence of a single analytic product map from compatible coordinate lifts, without assuming completeness of the target. -/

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
variable {I J : Type} [Fintype I] [Fintype J]
variable {U : Set (I → ℂ)} {T : Set (J → ℂ)}
variable {u : X → I → ℂ} {v : Y → J → ℂ} {i : (I → ℂ) → X} {j : (J → ℂ) → Y}
variable {s : Z → I → ℂ} {t : Z → J → ℂ}
variable (a : Atlas A) (b : Atlas B)
variable {C : Type} [CommRing C] {K : Ideal C}
variable {α : baseStalk A x →+* C} {β : baseStalk B y →+* C} {γ : baseStalk H z →+* C}

theorem of_param [IsNoetherianRing C] [IsLocalRing C]
    (d : Atlas H) (e : ∀ w, α (scalar a x w) = γ (scalar d z w))
    (f : ∀ w, β (scalar b y w) = γ (scalar d z w))
    (k : ∀ r ∈ maximalAt H z, γ r ∈ K) (hk : K ≠ ⊤)
    (l : ∀ r ∈ maximalAt B y, β r ∈ K)
    (m : Param A U u i x) (n : Param B T v j y)
    (hs : VectorHol H z s) (ht : VectorHol H z t)
    (es : u x = s z) (et : v y = t z)
    (hs' : Agree α γ u s) (ht' : Agree β γ v t) :
    ∃! θ : P a b x y →+* C, (∀ r, θ (fst a b x y r) = α r) ∧
      ∀ r, θ (snd a b x y r) = β r := by
  let π (p : ℕ) := Ideal.Quotient.mk (K ^ p)
  choose θ hθ using fun p : ℕ => (ProductGerm.extension a b ((π p).comp α) ((π p).comp β)
    (fun w => congrArg (π p) ((e w).trans (f w).symm)) (nil_at_level K l p)).exists
  have hv (r : P a b x y) : ∃ w : C, ∀ p, π p w = θ p r := by
    obtain ⟨g,hg⟩ := represents r
    obtain ⟨F,hF,w⟩ := ambient a b hg m n
    have t' : AnalyticAt ℂ F (s z,t z) := by rw [← es,← et]; exact hF
    obtain ⟨q,hq⟩ := of_hol (compose d (vector_pair hs ht) t')
    refine ⟨γ q,fun p => Eq.symm ?_⟩
    exact order a b d e k m.coordinates n.coordinates hs ht es et hs' ht' hF
      (hg.congr w) hq p (θ p) (hθ p).1 (hθ p).2
  obtain ⟨φ,hφ,_⟩ := realize hk θ hv
  have h1 (r) : φ (fst a b x y r) = α r :=
    separate hk fun p => (hφ _ p).trans ((hθ p).1 _)
  have h2 (r) : φ (snd a b x y r) = β r :=
    separate hk fun p => (hφ _ p).trans ((hθ p).2 _)
  refine ⟨φ,⟨h1,h2⟩,fun ψ hψ => Eq.symm ?_⟩
  exact ext_local a b φ ψ (fun r => (h1 r).trans (hψ.1 r).symm)
    (fun r => (h2 r).trans (hψ.2 r).symm) K hk
    (Ideal.map_le_iff_le_comap.mpr fun r hr => by
      change φ (snd a b x y r) ∈ K
      rw [h2]
      exact l r hr)
end Oka.Grauert.AnalyticEvaluation
