module

public import Oka.ForsterDimension
public import Oka.ForsterImmersion
public import Oka.SteinEmbedding

/-! Closed holomorphic embedding of a possibly nonreduced Stein space with bounded local embedding dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

theorem closed_of_tuple (s : I → Coeff X.R ⊤)
    (p : IsProperMap (X.A.tuple (fun k => X.T.map ⊤ (s k))))
    (h : Function.Injective (X.A.tuple (fun k => X.T.map ⊤ (s k)))) :
    Topology.IsClosedEmbedding (Coordinates.morphism s).base :=
  Topology.IsClosedEmbedding.of_comp (g := Subtype.val)
    Topology.IsEmbedding.subtypeVal
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (X.A.tuple_cont _) h p.isClosedMap)

theorem embedding (H : IsStein X.A) (D : ChartsLE X d) :
    ∃ f : X ⟶ Coordinates.space (Fin (6*d+3)), ClosedImmersion f := by
  obtain ⟨f,hf⟩ := H.proper_map (D.global H)
  choose u hu using fun i => X.T.map_surjective H X.coherent (f i)
  obtain ⟨g,hg,l⟩ := First.separating_coordinates H D
  let L := (Fin 2 × Fin (2*d+1)) ⊕ Fin (2*d+1)
  let e : L ≃ Fin (6*d+3) := Fintype.equivOfCardEq (by
    simp [L,Fintype.card_sum,Fintype.card_prod]; omega)
  let s := (Sum.elim u g) ∘ e.symm
  let i := fun k => e (.inr k)
  have t : s ∘ i = g := by ext1 k; simp [s,i]
  refine ⟨Coordinates.morphism s,Coordinates.closed_of_coordinates s i
    (closed_of_tuple s ?_ ?_) (t.symm ▸ l)⟩
  · exact proper_more hf (fun k => e (.inl k)) (fun k => by simp [s,hu])
  · intro x y h
    apply hg
    rw [← t]
    exact funext fun k => congrFun h (i k)
end Oka.Grauert.Forster
