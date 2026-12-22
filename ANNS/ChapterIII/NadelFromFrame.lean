module

public import ANNS.ChapterIII.NadelCutColumn

/-! # ANNS III.2.135. From square-integrable chart coefficients to the intrinsic weighted sheaf -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


variable {T : P.CurrentForm U p q} (ha : IncreasesTo g a s)

include ha in
theorem compact_rep (c : Cut (⟨d,le_top⟩ : P.Inside ⊤))
    (L : Slot d.dim 1 p q → H d.dim → ℂ) (hL : ∀ i, ChartMass s d (L i)) :
    ∃ T : P.CurrentForm ⊤ p q, Describes g h T (reconstructed g h d c L) := by
  have hf := reconstructed_finite g h d c L ha hL
  have he : truncate g h (tsupport c.val) (reconstructed g h d c L) =
      reconstructed g h d c L := by
    funext y
    by_cases hy : y ∈ tsupport c.val
    · exact truncate_mem g h hy
    rw [truncate,ite_eq_right hy,reconstructed,Finset.sum_apply]
    exact (Finset.sum_eq_zero fun i _ => by
      rw [atFibre_off g h (c.test_supported i) hy,smul_zero]).symm
  have hi := mass_on_compact g h hf.loc c.compact.isCompact
  rw [he] at hi
  obtain ⟨u,hu,_⟩ := realize_current g h ha hf.meas hi
  exact ⟨_,describes_rep g h _ hu⟩

include ha in
theorem weight_near_of_framed (hx : x ∈ d.base) (hd : d.base ≤ U)
    (ht : Framed s d p q (T.val ⟨d,hd⟩)) :
    ∃ (W : Opens X) (i : W ≤ U) (f : ∀ x,Fibre g h p q x), x ∈ W ∧
      MeasurableCoefficients g h f ∧ LocallyIntegrable (fieldMass g h s f) (dV g) ∧
      Describes g h (P.restrictCurrent p q i T) f := by
  choose L hL he using ht
  let e : P.Inside ⊤ := ⟨d,le_top⟩
  obtain ⟨c,hc⟩ := cut_at b (a := e) hx
  obtain ⟨O,hO,ho,hx'⟩ := mem_nhds_iff.mp hc
  let W : Opens X := ⟨O,ho⟩
  have hF := reconstructed_finite g h d c L ha hL
  obtain ⟨R,hR⟩ := compact_rep g h ha (d := d) c L hL
  let i := (d.cut_le W).trans hd
  refine ⟨(d.cut W).base,i,_,⟨hx,hx'⟩,hF.meas,hF.loc,?_⟩
  suffices heq : T.val ⟨d.cut W,i⟩ = R.val ⟨d.cut W,le_top⟩ by
    rw [column_eq (d := d.cut W) (T := T) (T' := R) i le_top heq]
    exact describes_restrict g h hR le_top
  funext l
  refine congrArg Subtype.val ((coefficientEquiv (Current (d.cut W).domain) d.dim p q).injective
    (a₁ := ⟨_,T.degree (d.cut W) i l⟩) (a₂ := ⟨_,R.degree (d.cut W) le_top l⟩) ?_)
  funext J K
  let j : Slot d.dim 1 p q := (l,J,K)
  refine (cut_coeff (T := T) (d := d) hd W j).trans (Eq.trans ?_
    (cut_coeff (T := R) (d := d) le_top W j).symm)
  rw [he j,hR d le_top j,coeffDistribution,restrict_density _ (hL j).1,
    restrict_density _ ((hF.regular ha).localL1 e j)]
  apply regular_on ((hL j).1.mono_set (d.cut_domain_le W))
    (((hF.regular ha).localL1 e j).mono_set (d.cut_domain_le W))
  intro z hz
  have h₀ := reconstructed_coefficient g h d c L ⟨z,d.cut_domain_le W hz⟩ j
  rw [show c.val (d.e.symm z) = 1 from hO hz.2.2,Complex.ofReal_one,one_mul] at h₀
  exact h₀.symm


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
