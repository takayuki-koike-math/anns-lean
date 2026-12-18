module

public import Oka.ConstructibleThin
public import Oka.AnalyticDimensionCut

/-! Reduction to the finitely many irreducible components meeting the inverse image of the specified compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

theorem by_components (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (c : IsCompact D)
    (l : ∀ T ∈ components X.A E, On Y (f.base '' (T \ F)) D) :
    On Y (f.base '' (E \ F)) D := by
  let G := {T ∈ components X.A E | (T ∩ (E ∩ f.base ⁻¹' D)).Nonempty}
  have k : G.Finite := AnalyticSets.on_compact X.atlas a (compact_over h c)
  let B := fun T : Set X => f.base '' (T \ F)
  have s : On Y (⋃₀ (B '' G)) D := by
    apply On.finite_union (k.image B)
    rintro _ ⟨T,m,rfl⟩
    exact l T m.1
  apply s.congr
  intro y hy
  constructor
  · rintro ⟨_,⟨T,m,rfl⟩,x,⟨hx,t⟩,rfl⟩
    exact ⟨x,⟨m.1.1.2.2 hx,t⟩,rfl⟩
  rintro ⟨x,⟨hx,t⟩,rfl⟩
  have z : x ∈ ⋃₀ components X.A E := by rwa [AnalyticSets.cover X.atlas a]
  obtain ⟨T,m,w⟩ := z
  exact ⟨B T,⟨T,⟨m,x,w,hx,hy⟩,rfl⟩,x,⟨w,t⟩,rfl⟩

theorem split (v : (f.base '' E) \ D ⊆ f.base '' (E \ F)) :
    f.base '' (E \ F) =
      ((f.base '' E) \ D) ∪ f.base '' ((E ∩ f.base ⁻¹' D) \ F) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset v (Set.image_mono ?_))
  swap
  · exact fun _ e => ⟨e.1.1,e.2⟩
  rintro _ ⟨x,⟨u,w⟩,rfl⟩
  by_cases t : f.base x ∈ D
  · exact Or.inr ⟨x,⟨⟨u,t⟩,w⟩,rfl⟩
  exact Or.inl ⟨⟨x,u,rfl⟩,t⟩
end Oka.Grauert.AnalyticSpace.Constructible
