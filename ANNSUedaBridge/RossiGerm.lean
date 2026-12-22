module

public import ANNSUedaBridge.RossiTrace
public import ANNSUedaBridge.RossiResidual

/-! # ANNS IV.6.15. A scalar criterion for the vanishing of the convergent germ class -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
namespace Patches
variable (S : Patches D W I)

open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
variable (e : SurfaceMatch L) (u : D.cycles)

theorem zero_of_exact (h : C ⊆ W) (b : A (O (surface L W)) S.B 0)
    (hb : d (O (surface L W)) S.B 0 b = S.edges e u) : D.toGerm u = 0 := by
  change (D.analytic u).cohomology = 0
  rw [← (D.analytic u).over_class (S.trace_total h) S.refinement,Cycle.zero_iff]
  let g := S.primitive e b
  let t (i : I) : (convergent C).group (S.trace i) :=
    ⟨fun x => stalk (g i) x.val.val x.property,fun p =>
      ⟨spread (S.B i),(spread (S.B i)).isOpen,p.property,lift (g i).val,regular _,fun _ _ => rfl⟩⟩
  refine ⟨t,fun i j p hi hj => eq_sub_iff_add_eq.mpr ?_⟩
  exact stalk_relation (f := u.val (S.idx i) (S.idx j)) (g := g i) (k := g j) (x:=p.val)
    (hf:=⟨S.within i hi,S.within j hj⟩) (hg:=hi) (hk:=hj)
    (fun z _ h1 h2 => S.difference e u b hb i j z h1 h2)

/-- The μ-jet correction need only work on a refinement through the center. -/
theorem zero_of_residual (h : C ⊆ W) {μ : ℕ}
    (m : IsComplexSpace (surface L W))
    (inj : Injective (Rossi.restriction m (Subtype.val ⁻¹' C) (scalars (surface L W)) μ 1))
    (b : A (O (surface L W)) S.B 0)
    (hb : ∀ t : Fin 2 → I, Multiple (R:=surface L W) (U:=S.part t) (Subtype.val ⁻¹' C) μ
      ((S.edges e u - d (O (surface L W)) S.B 0 b) t)) : D.toGerm u = 0 := by
  obtain ⟨v,hv⟩ := scalar_exact m inj S.total (S.edges e u) (S.cocycle e u) b hb
  exact S.zero_of_exact e u h v hv

end Patches
end RossiTest
end
end ANNS.ChapterIV.JetTopology
