module

public import ANNSUedaBridge.FormalTensorGenerators

/-! # ANNS IV.2.19. Restriction of rows and matrices, and local propagation of a column relation -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

abbrev cutRow (j : A ≤ B) (s : I → Coherence.Sec M B) (i : I) :=
  Coherence.cut M j (s i)

abbrev cutVec (j : A ≤ B) (s : I → Fun R B) (i : I) : Fun R A :=
  R.space.presheaf.map (homOfLE j).op (s i)

abbrev cutCols (j : A ≤ B) (s : K → I → Fun R B) (k : K) := cutVec j (s k)

omit [Fintype I] in
theorem coord_cut (j : A ≤ B) (b : x ∈ A) (s : I → Fun R B) :
    coord b (cutVec j s) = coord (j b) s :=
  funext fun i => germAt_res j b (s i)

omit [Fintype I] [Fintype K] in
theorem cols_cut (j : A ≤ B) (b : x ∈ A) (r : K → I → Fun R B) :
    cols b (cutCols j r) = cols (j b) r := funext fun k => coord_cut j b (r k)

omit [Fintype I] in
theorem vals_cut (j : A ≤ B) (b : x ∈ A) (s : I → Coherence.Sec M B) :
    vals b (cutRow j s) = vals (j b) s :=
  funext fun i => atGerm_cut j b (s i)

theorem equation_cut (j : A ≤ B) (b : x ∈ A) (s : I → Coherence.Sec M B) :
    equation b (cutRow j s) = equation (j b) s := by
  rw [equation,vals_cut]

theorem cut_spans (j : A ≤ B) {s : I → Coherence.Sec M B} (e : Spans M s) :
    Spans M (cutRow j s) := by
  rw [spans]
  intro x b z
  obtain ⟨a,v⟩ := (spans s).mp e x (j b) z
  refine ⟨a,Eq.trans ?_ v⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t : At M x => a i • t) (atGerm_cut j b (s i))

theorem equation_comp (b : x ∈ B) (s : I → Coherence.Sec M B) (t : K → I → Fun R B) :
    (equation b s).comp (linMap (cols b t)) =
      equation b (fun k => ∑ i, t k i • s i) := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply,linear_apply (cols b t) a,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact congrArg (fun z : At M x => a k • z) (atGerm_sum b s (t k)).symm

theorem span_near (b : x ∈ B) (s : I → Fun R B) (r : K → I → Fun R B)
    (e : coord b s ∈ Submodule.span (LocalRing R x) (Set.range (cols b r))) :
    ∀ᶠ y in 𝓝 x, ∀ d : y ∈ B,
      coord d s ∈ Submodule.span (LocalRing R y) (Set.range (cols d r)) := by
  obtain ⟨V,j,v,a,l⟩ := local_coordinates b s r e
  have u : linMap (cutCols j r) a = cutVec j s := by
    funext i
    rw [linear_apply,Finset.sum_apply]
    exact l i
  filter_upwards [V.isOpen.mem_nhds v] with y hy
  intro d
  rw [← range_linMap]
  refine ⟨coord hy a,?_⟩
  have q := congrArg (coord hy) u
  rw [coord_sum,cols_cut,coord_cut] at q
  exact q


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
