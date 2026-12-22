module

public import ANNSUedaBridge.PanelBoundary

/-! # ANNS IV.1.41. Holomorphic Čech coboundaries and derived classes on open sets. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
open scoped Panels Functions
variable (D : Panels C)

def sectionAt (b : D.Vertices) (i : Fin D.size) : (convergent C).group (D.trace i) :=
  ⟨fun q => stalk (b i) q.val.val q.property,fun p =>
    ⟨D.patch i,(D.patch i).isOpen,p.property,lift (b i).val,regular _,fun _ _ => rfl⟩⟩

theorem boundary_zero (b : D.Vertices) : D.toGerm (D.boundary b) = 0 := by
  apply (D.analytic (D.boundary b)).zero_iff.mpr
  refine ⟨D.sectionAt b,fun i j p hi hj => ?_⟩
  apply eq_sub_iff_add_eq.mpr
  refine stalk_relation (f := (D.boundary b).val i j) (g := b i) (k := b j) (x := p.val)
    (hf := ⟨hi,hj⟩) (hg := hi) (hk := hj) ?_
  intro y hy _ _
  exact eq_sub_iff_add_eq.mp (D.boundary_at b i j hy.1 hy.2)

def actualVertex (h : ∀ i,(D.patch i : Set X) ⊆ C)
    (b : ∀ i,(convergent C).group (D.trace i)) (i : Fin D.size) :
    (holomorphic X).group (D.patch i) := by
  let j (p : D.patch i) : D.trace i := ⟨⟨p.val,h i p.property⟩,p.property⟩
  refine ⟨fun p => (b i).val (j p),?_⟩
  intro p
  obtain ⟨Y,ho,hp,f,hf,he⟩ := (show Regular Subtype.val (b i).val from (b i).property) (j p)
  exact ⟨Y,ho,hp,f,hf,fun q => he (j q)⟩

/-- On an honest open set, vanishing in the derived cohomology is
already equivalent to a Čech primitive on the prescribed cover. -/
theorem boundary_iff (h : ∀ i,(D.patch i : Set X) ⊆ C) (u : D.cycles) :
    D.toGerm u = 0 ↔ ∃ b,D.boundary b = u := by
  refine ⟨fun e => ?_,by rintro ⟨b,rfl⟩; exact D.boundary_zero b⟩
  obtain ⟨b,hb⟩ := (D.analytic u).zero_iff.mp e
  let g (i : Fin D.size) := D.actualVertex h b i
  refine ⟨fun i => ofFunction _ (raw (g i)) (raw_hol _),D.ext_cycles ?_⟩
  intro i j x hi hj
  rw [D.boundary_at _ _ _ hi hj]
  change raw (g j) x - raw (g i) x = _
  rw [raw_at _ hj,raw_at _ hi,← map_sub]
  have hh := congrArg (AnalyticGerm.eval x) (hb i j ⟨x,h i hi⟩ hi hj)
  exact hh.symm.trans (value (u.val i j) ⟨hi,hj⟩)

end Panels

end
end ANNS.ChapterIV.JetTopology
