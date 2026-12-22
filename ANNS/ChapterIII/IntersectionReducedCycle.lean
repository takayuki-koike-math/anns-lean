module

public import ANNS.ChapterIII.IntersectionPair
public import ANNS.ChapterIII.IntersectionTransverse

/-! # ANNS III.2.144. Returning from signed cycles to reduced compact curves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Weil Principal Modification

open Components
variable (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2) (r : Resolver R)

def chooseSources : Sources R Z :=
  fun P => r (primeOf c h b P) (compact_component c P)

def curveCycle : Cycle R :=
  ∑ P ∈ indices c h,unitCycle (primeOf c h b P) (compact_component c P)

theorem linePair_curve :
    linePair h b r (curveCycle c h b) = number c h b (chooseSources c h b r) := by
  rw [curveCycle,map_sum,number]
  exact Finset.sum_congr rfl fun P _ => linePair_prime h b r (primeOf c h b P) (compact_component c P)

theorem pair_curve (D : Weil.Divisor R) :
    pair h b r (curveCycle c h b) D =
      number c h b (chooseSources c h b r) (lineOf h D) :=
  DFunLike.congr_fun (linePair_curve c h b r) _

theorem cycle_coeff (Q : Component R) :
    (curveCycle c h b).val.val Q =
      ∑ P ∈ indices c h,if Q = primeOf c h b P then (1:ℤ) else 0 := by
  change ((orderAt Q).comp (compactDivisors R).subtype) (curveCycle c h b) = _
  rw [curveCycle,map_sum]
  exact Finset.sum_congr rfl fun P _ => single_apply _ _

theorem cycle_one (P : components R Z) :
    (curveCycle c h b).val.val (primeOf c h b P) = 1 := by
  rw [cycle_coeff,Finset.sum_eq_single_of_mem P (mem_indices c h P),ite_eq_left rfl]
  intro Q _ hn
  exact ite_eq_right fun he => hn (Subtype.ext (congrArg (fun Q : Component R => Q.val) he.symm))

theorem cycle_mem (Q : Component R) :
    (curveCycle c h b).val.val Q ≠ 0 ↔ ∃ P,Q = primeOf c h b P := by
  constructor
  · intro hq
    by_contra hn
    exact hq (by
      rw [cycle_coeff]
      exact Finset.sum_eq_zero fun P _ => ite_eq_right fun hp => hn ⟨P,hp⟩)
  rintro ⟨P,rfl⟩
  rw [cycle_one]
  exact one_ne_zero

theorem cycle_reduced : Reduced (curveCycle c h b).val := by
  intro Q hq
  obtain ⟨P,rfl⟩ := (cycle_mem c h b Q).mp hq
  exact cycle_one c h b P

theorem cycle_support : Weil.support (curveCycle c h b).val = Z := by
  ext x
  constructor
  · rintro ⟨Q,hq,hx⟩
    obtain ⟨P,rfl⟩ := (cycle_mem c h b Q).mp hq
    exact P.property.1.2.2 hx
  intro hx
  obtain ⟨A,hA,ha⟩ := mem_sUnion.mp ((Components.cover (example_2_31_i h) c.analytic).ge hx)
  exact ⟨_,(cycle_mem c h b _).mpr ⟨⟨A,hA⟩,rfl⟩,ha⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection