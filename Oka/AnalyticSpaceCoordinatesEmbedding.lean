module

public import Oka.AnalyticSpaceCoordinatesSurjection

/-! Immersion criterion given reduced coordinates and finitely many generators of nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable {I : Type} [Fintype I]

variable {J L : Type} [Fintype J] {u : X → J → ℂ} (f : X ⟶ space I)
variable (b : Stein.Presentation X.A u)
variable (q : (I → ℂ) →L[ℂ] (J → ℂ)) (e : ∀ x, q (f.base x).val = u x)

include b e in
theorem embedding : Topology.IsEmbedding f.base :=
  Topology.IsEmbedding.of_comp f.base.hom.continuous
    (show Continuous (fun p : affine I => q p.val) from q.continuous.comp continuous_subtypeVal)
    ((show (fun p : affine I => q p.val) ∘ f.base = u from funext e).symm ▸ b.embedding)

include b e in
theorem reduced_onto (x : X) : Function.Surjective ((reduceMap f).stalkMap x) := by
  intro s
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  obtain ⟨F,hF,t⟩ := b.localRep x U h a
  have d : AnalyticAt ℂ (F ∘ q) (f.base x).val := hF.comp_of_eq (q.analyticAt _) (e x)
  have l : Hol (O I) (f.base x) (fun p => F (q p.val)) :=
    ((model _).represent _).mpr ⟨F ∘ q,d,EventuallyEq.rfl⟩
  obtain ⟨r,w⟩ := of_hol l
  refine ⟨r,(Rep.pull f.hol (x := x) w).unique ((from_section (A := X.A) h a).congr ?_)⟩
  filter_upwards [U.isOpen.mem_nhds h,t] with y hy k
  exact (sectionFn_apply a hy).trans ((k hy).trans (congrArg F (e y)).symm)

include b e in
theorem full_onto (x : X) (t : L → I)
    (h : RingHom.ker (reduce X.T x) =
      Ideal.span (range (fun i => global X.R x (tuple f (t i))))) :
    Function.Surjective (f.stalkMap x) := by
  apply onto f (reduced_onto f b q e x)
  rw [h]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let w : (space I).LocalRing (f.base x) := axis (f.base x) (t i)
  have g : f.stalkMap x w = global X.R x (tuple f (t i)) := tuple_germ f x _
  have k : w ∈ RingHom.ker ((reduce X.T x).comp (f.stalkMap x)) := by
    change f.stalkMap x w ∈ RingHom.ker (reduce X.T x)
    rw [g,h]
    exact Ideal.subset_span (mem_range_self i)
  have a : f.stalkMap x w ∈ Ideal.map (f.stalkMap x)
      (RingHom.ker ((reduce X.T x).comp (f.stalkMap x))) := Ideal.mem_map_of_mem (f.stalkMap x) k
  rw [g] at a
  exact a
end Coordinates
end Oka.Grauert.AnalyticSpace
