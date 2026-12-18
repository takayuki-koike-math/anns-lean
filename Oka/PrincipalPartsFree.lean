module

public import Oka.PrincipalPartsStructure

/-! A single sufficiently high jet detects local freeness at every point near a fixed compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

open LocalRank

def MaximalGrowth (b c : ℕ → ℕ) (n : ℕ) : Prop :=
  b n = b 0 * c n

theorem free_iff (m : Coherent X.R M) (x : X) :
    FreeNear M x (Forster.number M x) ↔
      ∀ k, ∃ n ≥ k, MaximalGrowth (absoluteLength M x) (ring x) n := by
  refine ⟨fun h k => ⟨k,le_rfl,?_⟩,fun h => ?_⟩
  · exact length_eq X.T X.scalars M x X.atlas (RingHom.ext X.reduce_constant) h (k+1)
  · apply (free_iff_length X.T X.scalars M x X.atlas (RingHom.ext X.reduce_constant) m).mpr
    intro k
    obtain ⟨n,e,w⟩ := h k
    exact ⟨n+1,e.trans (Nat.le_succ _),w⟩

theorem uniform_failure {α : Type} {F : Set α} (f : F.Finite) (P : α → ℕ → Prop) :
    ∀ᶠ n in atTop, ∀ b ∈ F, P b n → ∀ k, ∃ j ≥ k, P b j := by
  refine f.eventually_all.mpr ?_
  intro b _
  by_cases h : ∀ k, ∃ j ≥ k, P b j
  · exact Eventually.of_forall fun _ _ => h
  push Not at h
  obtain ⟨k,t⟩ := h
  exact (eventually_ge_atTop k).mono fun n l e => (t n l e).elim

theorem Profile.eventual_pair {B : X → ℕ → ℕ} (a : Profile (X := X) H)
    (u : Profile (X := X) B) (c : IsCompact K) (P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop) :
    ∃ (k : ℕ) (V : Opens X), K ⊆ V ∧ ∀ x ∈ V, ∀ n ≥ k,
      P (H x) (B x) n → ∀ i, ∃ j ≥ i, P (H x) (B x) j := by
  obtain ⟨L,l,t⟩ := exists_compact_superset c
  have v := (a.finite l).prod (u.finite l)
  obtain ⟨k,w⟩ := eventually_atTop.1 (uniform_failure v (fun b => P b.1 b.2))
  exact ⟨k,⟨_,isOpen_interior⟩,t,fun x hx n i =>
    w n i (H x,B x) ⟨⟨x,interior_subset hx,rfl⟩,⟨x,interior_subset hx,rfl⟩⟩⟩

theorem compact_free (m : Coherent X.R M) (c : IsCompact K) :
    ∃ (k : ℕ) (V : Opens X), K ⊆ V ∧ ∀ x ∈ V, ∀ n ≥ k,
      FreeNear M x (Forster.number M x) ↔
        absoluteLength M x n = Forster.number M x * ring x n := by
  obtain ⟨k,V,t,u⟩ := (absolute_profile m).eventual_pair (ring_profile X) c MaximalGrowth
  refine ⟨k,V,t,fun x hx n i => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact length_eq X.T X.scalars M x X.atlas (RingHom.ext X.reduce_constant) e (n+1)
  · exact (PrincipalParts.free_iff m x).mpr (u x hx n i e)
end Oka.Grauert.AnalyticSpace.PrincipalParts
