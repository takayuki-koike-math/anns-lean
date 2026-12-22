module

public import ANNS.ChapterIII.ConstantLineTransitions
public import ANNS.ChapterIII.RescaledLineFrame
public import ANNS.ChapterIII.UnitaryLineClasses
public import ANNS.ChapterIII.SmoothMetricExists
public import ANNS.ChapterIII.GeneralOneOnePotentials

/-! # ANNS III.2.131. Proposition III.2.131 for a holomorphic line bundle, with the structure from III.2.123 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


namespace Flatness
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 290000

variable [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1} (h : L.Metric)

open AnalyticGeometry AnalyticGeometry.SpaceBundle RankDescent
open AnalyticGeometry.Potentials.FlatLines
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

theorem overlap (d : X → L.Display)
    (hb : ∀ x, (d x).T ≤ (d x).base)
    (hw : ∀ i j x, x ∈ (d i).T → x ∈ (d j).T → h.weight (d i) x = h.weight (d j) x)
    (i j : X) :
    IsLocallyConstant (fun p : ↥((d i).T ⊓ (d j).T) ↦ (d i).coefficient (d j) 0 0 p.val) ∧
      ∀ p : ↥((d i).T ⊓ (d j).T), ‖(d i).coefficient (d j) 0 0 p.val‖ = 1 := by
  have hn (x : X) (hi : x ∈ (d i).T) (hj : x ∈ (d j).T) :=
    norm_one h _ _ (hb i hi) (hb j hj) (hw i j x hi hj)
  refine ⟨IsLocallyConstant.iff_isOpen_fiber.mpr ?_,fun p ↦ hn _ p.property.1 p.property.2⟩
  intro z
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc := (d i).coefficient_good (d j) 0 0 (hb i p.property.1) (hb j p.property.2)
  have hl := near_constant hc (by
    filter_upwards [(d i).T.isOpen.eventually_mem p.property.1,
      (d j).T.isOpen.eventually_mem p.property.2] with x hi hj
    exact hn x hi hj)
  filter_upwards [(continuous_subtypeVal.continuousAt (x := p)).eventually hl] with y hy
  exact hy.trans hp

variable [T2Space X] [SecondCountableTopology X]

theorem flat_of_equal (d : X → L.Display) (hd : ∀ x, x ∈ (d x).T)
    (hb : ∀ x, (d x).T ≤ (d x).base)
    (hw : ∀ i j x, x ∈ (d i).T → x ∈ (d j).T → h.weight (d i) x = h.weight (d j) x) :
    Flat.definition_2_123 A.object L.sheaf 1 := by
  refine ⟨one_pos,atlasFrames d hd,?_⟩
  intro i j
  apply (Flat.reduced_iff (example_2_31_i A.manifold) (Components.manifold_reduced A.manifold)).mpr
  let M (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ z
  let f := fun p : ↥((d i).T ⊓ (d j).T) ↦ (d i).coefficient (d j) 0 0 p.val
  have ht : Flat.value (X := A.object) ((atlasFrames d hd).transition.matrix i j) = M ∘ f := by
    funext p
    apply Matrix.ext
    intro u v
    rw [Subsingleton.elim u 0,Subsingleton.elim v 0]
    exact atlasFrame_entry d hd i j p
  rw [ht]
  obtain ⟨hl,hn⟩ := overlap h d hb hw i j
  exact ⟨hl.comp M,fun p ↦ Flat.one_by_one _ (hn p)⟩

variable (E : Object A 1)

abbrev realFirst :=
  let _ := A.locallyCompact
  realC1 (X := TopCat.of X) E.data

theorem flat_implies_zero (hf : HasFlatStructure E) :
    realFirst E = 0 := by
  let := A.locallyCompact
  obtain ⟨Q,⟨e⟩,u⟩ := (presentation_iff E).mp hf
  exact (ChernInvariance.realC1_eq (E.data.isoEquiv Q.data e)).trans (ChernInvariance.zero u)

theorem zero_implies_flat (dd : DoubleLemma A) (hc : realFirst E = 0) :
    HasFlatStructure E := by
  let := A.locallyCompact
  obtain ⟨h⟩ := E.data.metric_exists_countable
  obtain ⟨f,hr,he⟩ := potential h dd hc
  choose d hd hb hw using adjusted_frames h f hr he
  exact flat_of_equal h d hd hb fun i j x hi hj ↦ (hw i x hi).trans (hw j x hj).symm

theorem proposition_2_131 (dd : DoubleLemma A) :
    HasFlatStructure E ↔ realFirst E = 0 :=
  ⟨flat_implies_zero E,zero_implies_flat E dd⟩

theorem compact_kahler [CompactSpace X] (hg : g.Kahler) :
    HasFlatStructure E ↔ realFirst E = 0 :=
  proposition_2_131 E fun _ hw ↦ flat_potential g hg hw

theorem first_vanishing (hv : Vanishes A) :
    HasFlatStructure E ↔ realFirst E = 0 :=
  proposition_2_131 E fun _ hw ↦ lemma_2_118_general hv hw

theorem original [ParacompactSpace X] (dd : DoubleLemma A) :
    HasFlatStructure E ↔ realC1 (X := TopCat.of X) E.data = 0 :=
  proposition_2_131 E dd

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
