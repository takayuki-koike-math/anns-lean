module

public import ANNS.ChapterIII.L2GraphCurrent

/-! # ANNS III.2.119. Vanishing under a strictly positive constant lower bound on the Nakano operator -/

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

open ANNS.NonnegativeCohomology Dolbeault
variable [CompactSpace X]

def compactTests (P : Presentation A V r) (p q : ℕ) : P.Form ⊤ p q ≃ₗ[ℂ] Tests P p q where
  toFun v := ⟨P.asMixed ⊤ p q v,v.property.2,univ,isCompact_univ,
    fun _ _ h ↦ (h trivial).elim⟩
  invFun := testAsForm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem compactTests_d (v : P.Form ⊤ p q) :
    compactTests P p (q+1) (P.dbar ⊤ p q v) = testD P p q (compactTests P p q v) := rfl

theorem compact_embed_closed (v : P.Form ⊤ p q) (hv : P.dbar ⊤ p q v = 0) :
    embed g h p q (compactTests P p q v) ∈ (dolbeault g h p q).ker := by
  apply graph_zero.mp
  have he := smooth_in_domain g h (compactTests P p q v)
  rwa [← compactTests_d,hv,map_zero,map_zero] at he

theorem primitive_current (hg : g.Kahler)
    {c : ℝ} (hc : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (v : P.Form ⊤ p (q+1)) (hv : P.dbar ⊤ p (q+1) v = 0) :
    ∃ u : P.CurrentForm ⊤ p q, P.currentDbar ⊤ p q u = P.embedForm ⊤ p (q+1) v := by
  obtain ⟨f,he,_⟩ := compact_existence g h hg hc hb _ (compact_embed_closed g h v hv)
  exact ⟨asDistribution g h p q f,(distribution_graph g h g.complete_compact he).trans
    (asDistribution_test g h (compactTests P p (q+1) v))⟩

theorem vanishing_of_bound (hg : g.Kahler)
    {c : ℝ} (hc : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c)) :
    Subsingleton (Dol P p (q+1)) := by
  have hz : ∀ v : Dol P p (q+1),v = 0 := by
    intro z
    refine Quotient.inductionOn z ?_
    intro t
    change classOf (P.dbar ⊤ p) (fun _ u ↦ P.dbar_square u) _ t = 0
    apply (toCurrents P b p (q+1)).injective
    rw [current_class]
    have hzero : toCurrents P b p (q+1) 0 = 0 :=
      (toCurrents P b p (q+1)).toAddEquiv.map_zero
    rw [hzero]
    obtain ⟨f,hf⟩ := primitive_current g h hg hc hb t.val t.property
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨f,Subtype.ext hf⟩
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
