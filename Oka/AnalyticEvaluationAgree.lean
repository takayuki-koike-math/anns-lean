module

public import Oka.AnalyticEvaluationExpansion

/-! Agreement on linear functions is stable under scalar extension, pairing and formation of finite tuples. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x : X} {y : Y}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {I J : Type}
variable {u : X → V} {v : Y → V} {F : V → ℂ}

variable {C E : Type} [CommRing C] [CommRing E]
variable {α : baseStalk A x →+* C} {β : baseStalk B y →+* C}

theorem Agree.comp (h : Agree α β u v) (π : C →+* E) :
    Agree (π.comp α) (π.comp β) u v :=
  fun l _ _ hr hs => congrArg π (h l _ _ hr hs)

theorem Agree.pair {u' : X → W} {v' : Y → W}
    (hu : VectorHol A x u) (hv : VectorHol B y v)
    (hu' : VectorHol A x u') (hv' : VectorHol B y v')
    (h : Agree α β u v) (k : Agree α β u' v') :
    Agree α β (fun z => (u z, u' z)) (fun z => (v z, v' z)) := by
  intro l r s hr hs
  let i := l.comp (ContinuousLinearMap.inl ℂ V W)
  let j := l.comp (ContinuousLinearMap.inr ℂ V W)
  have t (a : V) (b : W) : l (a,b) = i a + j b := by
    change l (a,b) = l (a,0) + l (0,b)
    rw [← map_add]
    simp
  obtain ⟨d,hd⟩ := of_hol (hu i)
  obtain ⟨e,he⟩ := of_hol (hv i)
  obtain ⟨f,hf⟩ := of_hol (hu' j)
  obtain ⟨g,hg⟩ := of_hol (hv' j)
  rw [(hr.congr (g := (i ∘ u) + (j ∘ u')) (Eventually.of_forall fun z =>
    t (u z) (u' z))).unique (hd.add hf),
    (hs.congr (g := (i ∘ v) + (j ∘ v')) (Eventually.of_forall fun z =>
    t (v z) (v' z))).unique (he.add hg),map_add,map_add,h i _ _ hd he,k j _ _ hf hg]

theorem rep_linear [Fintype I] (a : Atlas A) {w : X → I → ℂ}
    {t : I → baseStalk A x} (ht : ∀ i, Rep A (t i) (fun z => w z i))
    (l : (I → ℂ) →L[ℂ] ℂ) :
    Rep A (∑ i, t i * scalar a x (l (Pi.single i 1))) (l ∘ w) := by
  have m := rep_sum Finset.univ (a := fun i => t i * scalar a x (l (Pi.single i 1)))
    (u := fun i z => w z i * l (Pi.single i 1))
    (fun i _ => (ht i).mul (rep_const a _))
  refine m.congr (Eventually.of_forall fun z => ?_)
  have e : ∑ i, w z i • (Pi.single i (1 : ℂ) : I → ℂ) = w z := by
    simpa using add_differences (0 : I → ℂ) (w z)
  have he := congrArg l e
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he

theorem tuple [Fintype I] (a : Atlas A) (b : Atlas B)
    (h : ∀ z, α (scalar a x z) = β (scalar b y z))
    {w : X → I → ℂ} {t : Y → I → ℂ}
    {r : I → baseStalk A x} {s : I → baseStalk B y}
    (hr : ∀ i, Rep A (r i) (fun z => w z i)) (hs : ∀ i, Rep B (s i) (fun z => t z i))
    (he : ∀ i, α (r i) = β (s i)) : Agree α β w t := by
  intro l p q hp hq
  rw [hp.unique (rep_linear a hr l),hq.unique (rep_linear b hs l),map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_mul,he,h]
end Oka.Grauert.AnalyticEvaluation
