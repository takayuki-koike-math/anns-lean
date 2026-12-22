module

public import ANNS.ChapterIII.ToroidalGroup
public import ANNS.ChapterIII.PicardExactSequence
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterIII.CartanHolomorphy
public import ANNS.ChapterIII.DolbeaultDomainCartan
public import ANNS.ChapterIII.ManifoldCoherence
public import ANNS.ChapterIII.LineCechPull

/-! # ANNS III.2.202. Triviality of the analytic Picard group of affine space via (193) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


variable (n : ℕ)

abbrev whole := (⊤ : Opens (H n))
abbrev affine := Atlas.domain (whole n)

theorem whole_convex : Cartan.DomainConvex (whole n) := by
  apply Cartan.DomainOfHolomorphy.convex
  intro U _ _ e
  have j : (U ∩ frontier (univ : Set (H n))).Nonempty := e
  simp at j

theorem affine_hol : Subsingleton (Hs (O (affine n).object) 1) :=
  (Cartan.vanishing_iff (SheafOfModules.unit (affine n).scalarSheaf) 1).mp
    (Domains.on_domain (whole_convex n) (affine n).coherent 1 one_pos)

theorem affine_int : Subsingleton (Hs (Z (affine n).object) 2) := by
  let _ : ContractibleSpace (whole n) :=
    (convex_univ : Convex ℝ (univ : Set (H n))).contractibleSpace ⟨0,trivial⟩
  exact SingularEdge.contractible_positive (X:=TopCat.of (whole n))
    (affine n).locally_contractible ℤ (by decide)

theorem pic_trivial : Subsingleton (Classes (affine n).object) := by
  have h := example_2_31_i (affine n).manifold
  let _ := affine_int n
  let _ := affine_hol n
  have he (L : Classes (affine n).object) : L = 0 := by
    obtain ⟨x,rfl⟩ := (c1_iff h L).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim x 0,map_zero]
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem units_vanish : Subsingleton ((affine n).units.H 1) := by
  let _ := pic_trivial n
  exact (picIso (affine n).object).surjective.subsingleton

end ANNS.ChapterIII.Kazama.Toroidal
