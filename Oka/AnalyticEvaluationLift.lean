module

public import Oka.AnalyticEvaluationParam

/-! Lifting any finite holomorphic coordinate system to a common analytic presentation, and the universal property on local rings. -/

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

/-- Agreement on residue fields with the given evaluation on the receiving algebra. -/
def Based (ρ : C →+* ℂ) (α : baseStalk A x →+* C) : Prop :=
  ∀ r, ρ (α r) = StalkRing.eval (unthick A) x r

variable {ρ : C →+* ℂ}

theorem Based.local_mem (h : Based ρ α) (r) (hr : r ∈ maximalAt A x) :
    α r ∈ RingHom.ker ρ := (h r).trans ((mem_maximal (unthick A) r).mp hr)

theorem lift_coordinates (d : Atlas H)
    (e : ∀ w, α (scalar a x w) = γ (scalar d z w))
    (l : Based ρ α) (k : Based ρ γ) (o : Function.Surjective γ)
    (h : VectorHol A x u) :
    ∃ s : Z → I → ℂ, VectorHol H z s ∧ u x = s z ∧ Agree α γ u s := by
  choose r hr using fun i : I => of_hol (h (ContinuousLinearMap.proj i))
  choose q hq using fun i => o (α (r i))
  choose g hg using fun i => represents (q i)
  refine ⟨fun w i => g i w,vector_tuple d (fun i => (hg i).hol),?_,
    tuple a d e hr hg (fun i => (hq i).symm)⟩
  funext i
  exact (hr i).eval.symm.trans ((l _).symm.trans ((congrArg ρ (hq i).symm).trans
    ((k _).trans (hg i).eval)))

theorem extension [IsNoetherianRing C] [IsLocalRing C]
    (d : Atlas H) (e : ∀ w, α (scalar a x w) = γ (scalar d z w))
    (f : ∀ w, β (scalar b y w) = γ (scalar d z w))
    (l : Based ρ α) (r : Based ρ β) (k : Based ρ γ) (o : Function.Surjective γ) :
    ∃! θ : P a b x y →+* C, (∀ m, θ (fst a b x y m) = α m) ∧
      ∀ m, θ (snd a b x y m) = β m := by
  obtain ⟨_,_,_,_,m⟩ := exists_model a x
  obtain ⟨_,_,_,_,n⟩ := exists_model b y
  obtain ⟨s,hs,es,hs'⟩ := lift_coordinates a d e l k o m.atPoint.coordinates
  obtain ⟨t,ht,et,ht'⟩ := lift_coordinates b d f r k o n.atPoint.coordinates
  have hk : RingHom.ker ρ ≠ ⊤ := by
    intro h
    have t : 1 ∈ RingHom.ker ρ := h.symm ▸ (show (1 : C) ∈ (⊤ : Ideal C) from trivial)
    exact one_ne_zero ((map_one ρ).symm.trans (RingHom.mem_ker.mp t))
  exact of_param a b d e f k.local_mem hk r.local_mem m.atPoint n.atPoint hs ht es et hs' ht'
end Oka.Grauert.AnalyticEvaluation
