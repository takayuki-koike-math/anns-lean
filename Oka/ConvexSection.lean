module

public import Oka.SteinFactorReduction
public import Oka.SteinApproximation

/-! Holomorphic functions on open sets, with the values outside the open set left arbitrary. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

def Hol (A : Functions X) (U : Opens X) (t : X → ℂ) : Prop :=
  ∃ s : Coeff A.R U, ∀ x : U, A.ev x s = t x

variable {s t : X → ℂ}

theorem Hol.congr (h : Hol A U s) (e : EqOn s t U) : Hol A U t := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun x => (ha x).trans (e x.property)⟩

theorem Hol.mono (h : Hol A U s) (i : V ≤ U) : Hol A V s := by
  obtain ⟨a,ha⟩ := h
  exact ⟨ρ A.R i a,fun x => (A.res i x a).trans (ha _)⟩

theorem Hol.add (h : Hol A U s) (k : Hol A U t) : Hol A U (fun x => s x + t x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,fun x => by rw [map_add,ha,hb]⟩

theorem Hol.sub (h : Hol A U s) (k : Hol A U t) : Hol A U (fun x => s x - t x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a-b,fun x => by rw [map_sub,ha,hb]⟩

theorem hol_global (s : A.Global) : Hol A ⊤ (A.val s) := ⟨s,fun _ => rfl⟩

theorem Hol.global (h : Hol A ⊤ s) : ∃ t : A.Global, A.val t = s := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,funext fun x => ha ⟨x,trivial⟩⟩

theorem hol_local (h : ∀ x ∈ U, ∃ V : Opens X, V ≤ U ∧ x ∈ V ∧ Hol A V s) : Hol A U s := by
  apply A.glue
  intro x hx
  obtain ⟨V,i,hv,a,ha⟩ := h x hx
  exact ⟨V,i,hv,a,ha⟩

def Convex (A : Functions X) : Prop :=
  ∀ K : Set X, IsCompact K → IsCompact (A.hull K)

theorem hull_mono (A : Functions X) (h : K ⊆ L) : A.hull K ⊆ A.hull L :=
  fun _ hx t r ht => hx t r (fun x hx => ht x (h hx))

theorem hull_hull (A : Functions X) (K : Set X) : A.hull (A.hull K) = A.hull K :=
  Subset.antisymm (fun _ hx t r ht => hx t r (fun _ hy => hy t r ht)) (A.sub_hull _)
end Oka.Grauert.Convexity
