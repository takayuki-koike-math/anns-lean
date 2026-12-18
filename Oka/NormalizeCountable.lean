module

public import Oka.NormalizeChartEmbedding

/-! Uniform chart data and second countability without a global dimension bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- One chart in the base with a common system of generators at every point. -/
theorem data_near (a : Atlas A) (p : X) :
    ∃ (U : Opens X) (_ : p ∈ U) (n : ℕ) (Z : Set (Fin n → ℂ))
      (u : X → (Fin n → ℂ)) (v : (Fin n → ℂ) → X)
      (I : Type) (_ : Fintype I) (G : I → X → ℂ),
      (∀ x : U, Param A Z u v x) ∧ (∀ x : U, Frame A G x) := by
  obtain ⟨n,Z,u,v,m⟩ := exists_model a p
  obtain ⟨I,i,G,h⟩ := uniform a p
  obtain ⟨s,hs,ho,hp⟩ := mem_nhds_iff.mp (m.and h)
  exact ⟨⟨s,ho⟩,hp,n,Z,u,v,I,i,G,fun x => (hs x.property).1,fun x => (hs x.property).2⟩

variable [T2Space X] [LocallyCompactSpace X]

theorem second_near (a : Atlas A) (p : X) :
    ∃ U : Opens X, p ∈ U ∧ SecondCountableTopology (pre (projection A) U) := by
  obtain ⟨U,hp,_,_,_,_,_,_,_,m,t⟩ := data_near a p
  exact ⟨U,hp,(chart_embedding m t).secondCountableTopology⟩

theorem second [SecondCountableTopology X] (a : Atlas A) : SecondCountableTopology (Branch A) := by
  choose U hu t using second_near a
  obtain ⟨s,hs,e⟩ := isOpen_iUnion_countable (fun x => (U x : Set X)) (fun x => (U x).isOpen)
  let _ := hs.to_subtype
  let D (x : s) : Set (Branch A) := pre (projection A) (U x)
  have : ∀ x, SecondCountableTopology (D x) := fun x => t _
  refine secondCountableTopology_of_countable_cover (U := D)
    (fun x => (pre (projection A) (U x)).isOpen) (eq_univ_of_forall fun z => ?_)
  have i : z.base ∈ ⋃ x ∈ s, (U x : Set X) := by
    rw [e]
    exact mem_iUnion.mpr ⟨_,hu z.base⟩
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp i
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩
end Oka.Grauert.Normalize
