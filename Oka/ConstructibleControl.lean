module

public import Oka.ConstructibleGeneric

/-! Finite ranges and constructible level sets on the compact part of a closed subset, with assembly over analytic components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 285000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

structure Controlled (H : X → α) (E K : Set X) : Prop where
  finite : (H '' (E ∩ K)).Finite
  level : ∀ b : α, On X (E ∩ {x | H x = b}) K

theorem controlled_constant (s : Formula X E) (b : α) (v : ∀ x ∈ E, H x = b) :
    Controlled H E K := by
  refine ⟨(finite_singleton b).subset ?_,fun r => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact v x hx.1
  by_cases e : b = r
  · exact (s.on K).congr fun x _ => ⟨fun h => ⟨h,(v x h).trans e⟩,And.left⟩
  apply (On.empty X K).congr
  exact fun x _ => ⟨False.elim,fun h => e ((v x h.1).symm.trans h.2)⟩

theorem Controlled.union (a : Controlled H E K) (b : Controlled H F K) :
    Controlled H (E ∪ F) K := by
  constructor
  · rw [union_inter_distrib_right,image_union]
    exact a.finite.union b.finite
  intro r
  rw [union_inter_distrib_right]
  exact (a.level r).union (b.level r)

theorem controlled_components (a : AnalyticSubset X.A E) (c : IsCompact K)
    (l : ∀ T ∈ components X.A E, Controlled H T K) : Controlled H E K := by
  let G := {T ∈ components X.A E | (T ∩ K).Nonempty}
  have k : G.Finite := AnalyticSets.on_compact X.atlas a c
  have j : ∀ x ∈ K, x ∈ E → ∃ T ∈ G, x ∈ T := by
    intro x hx e
    obtain ⟨T,m,t⟩ := (show x ∈ ⋃₀ components X.A E by rwa [AnalyticSets.cover X.atlas a])
    exact ⟨T,⟨m,x,t,hx⟩,t⟩
  constructor
  · refine (k.biUnion (fun T h => (l T h.1).finite)).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨T,t,v⟩ := j x hx.2 hx.1
    exact mem_iUnion₂.mpr ⟨T,t,x,⟨v,hx.2⟩,rfl⟩
  intro b
  let A := fun T : Set X => T ∩ {x | H x = b}
  have u : On X (⋃₀ (A '' G)) K := by
    apply On.finite_union (k.image A)
    rintro _ ⟨T,h,rfl⟩
    exact (l T h.1).level b
  apply u.congr
  intro x hx
  constructor
  · rintro ⟨_,⟨T,h,rfl⟩,v,e⟩
    exact ⟨h.1.1.2.2 v,e⟩
  rintro ⟨v,e⟩
  obtain ⟨T,t,y⟩ := j x hx v
  exact ⟨A T,⟨T,t,rfl⟩,y,e⟩
end Oka.Grauert.AnalyticSpace.Constructible
