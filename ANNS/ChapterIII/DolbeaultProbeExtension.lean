module

public import ANNS.ChapterIII.DolbeaultChartAction
public import ANNS.ChapterIII.DolbeaultChartElliptic
public import ANNS.ChapterIII.CompactHarmonicForms
public import ANNS.ChapterIII.DisplayTestFrame

/-! # ANNS III.2.120. Extension by zero of a coefficient test in a display -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def localPiece : P.Form a.val.base p q :=
  let w : Column a.val.domain r := fun j ↦ includeTest _ φ ⊗ₜ[ℂ] unit l j
  have hw : TypedColumn p q w := fun j ↦ by
    unfold w unit
    rw [Pi.single_apply]
    split
    · exact pure_mem _ _ _
    · rw [tmul_zero]
      exact Submodule.zero_mem _
  ⟨(a.val.fromColumn w).val,(a.val.fromColumn w).property,fun c hc ↦
    c.transform_degree a.val hc hw⟩

omit [T2Space X] [CompactSpace X] in
theorem point_localPiece (hx : x ∈ a.val.base) (i : Fin r) :
    Form.point (localPiece a l φ) a.val x i = φ (a.val.e x) • unit l i := by
  rw [Form.point_eq _ _ le_rfl hx,localPiece,Display.atPoint,a.val.fromColumn_apply,
    evaluate_basic]
  rfl

omit [T2Space X] [CompactSpace X] in
theorem carrier_compact {K : Set (H a.val.dim)} (hk : IsCompact K) (hs : K ⊆ a.val.domain) :
    IsCompact (a.val.e.symm '' K) :=
  hk.image_of_continuousOn (a.val.e.continuousOn_symm.mono fun _ hy ↦ (hs hy).1)

omit [CompactSpace X] in
theorem piece_exists :
    ∃ v : P.Form ⊤ p q, ∀ (c : P.Display) y, y ∈ c.base → ∀ i,
      Form.point v c y i = zeroValues a (localPiece a l φ) c y i := by
  have hk := carrier_compact a φ.hasCompactSupport φ.tsupport_subset
  have hs : a.val.e.symm '' tsupport φ ⊆ a.val.base :=
    image_subset_iff.mpr fun _ hy ↦ a.val.from_domain (φ.tsupport_subset hy)
  have hn (y) (hy : y ∈ a.val.base) (ho : y ∉ a.val.e.symm '' tsupport φ) (i : Fin r) :
      Form.point (localPiece a l φ) a.val y i = 0 := by
    have hne : a.val.e y ∉ tsupport φ :=
      fun ht ↦ ho ⟨_,ht,a.val.e.left_inv (a.val.source hy)⟩
    rw [point_localPiece a l φ hy,image_eq_zero_of_notMem_tsupport hne,zero_smul]
  obtain ⟨v,hv,_⟩ := (zeroValues_smooth a _ hk.isClosed hs hn).assemble
  exact ⟨v,fun c y hy ↦ hv c y hy trivial⟩

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
