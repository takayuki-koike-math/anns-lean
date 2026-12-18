module

public import ANNS.ChapterIII.ProperDirectImage
public import ANNS.ChapterIII.FiniteFibreSections

/-! # ANNS III.2.54. Finite local generators for sections over inverse images -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace FiniteDimension

open Dimension
open Atlas.Ramification (FiniteMap)
open Oka.Transfer (pre pre_le Fiber FiniteOver)
open scoped ENat

variable (f : R ⟶ T) {Y : Opens T.space} {y : T.space}

open ThickModel

abbrev above (Y : Opens T.space) := pre (base f) Y

theorem generators (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : IsProperMap f.val.base) (y : T.space) :
    ∃ (U : Opens T.space) (_ : y ∈ U) (K : Type) (_ : Fintype K)
        (s : K → Sections R.space (above f U)),
    ∀ (V : Opens T.space) (i : V ≤ U) (t : Sections R.space (above f V))
      (p : T.space), p ∈ V → ∃ (W : Opens T.space) (j : W ≤ V), p ∈ W ∧
        ∃ a : K → Sections T.space W,
          (∑ b, (show Sections R.space (above f W) from f.val.c.app (op W) (a b)) *
            R.space.presheaf.map (homOfLE (pre_le (base f) (j.trans i))).op (s b)) =
            R.space.presheaf.map (homOfLE (pre_le (base f) j)).op t := by
  have hc := coherent_direct f h kT hf h.coherent
  exact Oka.Transfer.base_span (Modules.mapRing (ringed f))
    ((coherent_iff_oka _).mp hc).1 y

theorem coefficients (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : FiniteMap f) (x : R.space) :
    ∃ (K : Type) (_ : Fintype K) (b : K → LocalRing R x),
      ∀ z, ∃ a : K → LocalRing T (f.val.base x), (∑ i, localMap f x (a i) * b i) = z := by
  let := h.hausdorff
  obtain ⟨U,hu,K,hK,s,hs⟩ := generators f h kT hf.1 (f.val.base x)
  let b (i : K) := germAt R (x := x) (U := above f U) hu (s i)
  refine ⟨K,hK,b,fun z ↦ ?_⟩
  obtain ⟨V,i,hv,t,ht⟩ := lift_germ f (finite_over f hf) hu z
  obtain ⟨W,j,hw,a,ha⟩ := hs V i t (f.val.base x) hv
  have hx : x ∈ above f W := hw
  have e := congrArg (germAt R hx) ha
  rw [map_sum,germAt_res,ht] at e
  refine ⟨fun l ↦ germAt T hw (a l),Eq.trans ?_ e⟩
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul,germAt_res]
  exact congrArg (· * b l) (PresheafedSpace.stalkMap_germ_apply f.val.toHom W x hw (a l))

end FiniteDimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
