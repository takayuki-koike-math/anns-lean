module

public import ANNS.ChapterIII.OhsawaBoundaryIdentity

/-! # ANNS III.2.192. The ambient distribution has compact support contained in the domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2320000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)

variable [T2Space X]
open DisplayProbe LocalDolbeault Positivity TensorProduct
variable {U T : Opens X} {u v : L2Forms g h p q}
variable {f w : ∀ x, Fibre g h p q x}

theorem part_locally_zero (u : L2Forms g h p q) (U : Opens X)
    (a : ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ part W (asDistribution g h p q u) = 0) :
    part U (asDistribution g h p q u) = 0 := by
  let := b.charted
  have := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let C := {W : Opens X // part W (asDistribution g h p q u) = 0}
  let F : C → Set X := fun W => (W.val : Set X)
  have cover : (U : Set X) ⊆ ⋃ i, F i := by
    intro x hx
    obtain ⟨W,z,d⟩ := a x hx
    exact mem_iUnion.mpr ⟨⟨W,d⟩,z⟩
  obtain ⟨I,hI,c⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set X)).elim_countable_subcover
    F (fun i => i.val.isOpen) cover
  apply current_zero_of_ae g
  apply ae_restrict_of_ae_restrict_of_subset c
  exact (ae_restrict_biUnion_iff (μ := dV g) F hI (fun x => sectionOf g h u x = 0)).mpr
    fun i _ => ae_of_current_zero g i.property

theorem OutsideEquations.support (u : L2Forms g 𝕙 0 0)
    (h : OutsideEquations Ω (asDistribution g 𝕙 0 0 u))
    (a : SmoothBoundary A Ω) (c : IsCompact (closure (Ω : Set X))) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧
      ∀ U : Opens X, Disjoint (U : Set X) K → part U (asDistribution g 𝕙 0 0 u) = 0 := by
  let K : Set X := {x | ¬ ∃ U : Opens X, x ∈ U ∧ part U (asDistribution g 𝕙 0 0 u) = 0}
  have m : IsClosed K := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨W,r,w⟩ := not_not.mp hx
    exact mem_of_superset (W.isOpen.mem_nhds r) fun _ t e => e ⟨W,t,w⟩
  have k : K ⊆ Ω := by
    intro x hx
    by_contra i
    exact hx (h.near a i)
  refine ⟨K,c.of_isClosed_subset m (k.trans subset_closure),k,fun W e => ?_⟩
  apply part_locally_zero g
  exact fun _ hx => not_not.mp (disjoint_left.mp e hx)

end ANNS.ChapterIII.Ohsawa.Hartogs
