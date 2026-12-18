module

public import ANNS.ChapterIII.TwoGenerators
public import ANNS.ChapterIII.TransformOpen
public import ANNS.ChapterIII.DivisorGlobalIdeal

/-! # ANNS III.2.74. Reading Weil coefficients of an invertible ideal from a principal chart. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}

open Twist

theorem restrict_ideal (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (g : IsComplexManifold T)
    {D : Cartier.Divisor R} (hd : DefinesIdeal I D)
    {s : Sections T.space ⊤} (hs : Regular T s)
    (e : extendIdeal i I = singletonIdeal T s) :
    Weil.restrict i (example_2_31_i g) (toWeil h D) = Principal.divisor g (liftUnit hs) := by
  obtain ⟨he,rfl⟩ := hd
  have hp := isTotal (example_2_31_i h) (example_2_31_i g) (full_open i) D
  have hk : DefinesIdeal (extendIdeal i (ideal he)) (Cartier.principal T ⊤ (liftUnit hs)) := by
    refine ⟨global_effective hs,?_⟩
    rw [e,global_ideal (global_effective hs) hs rfl]
    rfl
  have ht := hk.unique ⟨hp.effective he,(hp.ideal_eq he).symm⟩
  rw [← transform_open i h g,transform_cartier,← ht]
  rfl

theorem read_chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (g : IsComplexManifold T)
    {D : Cartier.Divisor R} (hd : DefinesIdeal I D)
    {s : Sections T.space ⊤} (hs : Regular T s)
    (e : extendIdeal i I = singletonIdeal T s)
    (B : Weil.Component T) (P : Weil.Component R)
    (hc : i.val.base ⁻¹' P.val = B.val) :
    (toWeil h D).val P = (Principal.divisor g (liftUnit hs)).val B := by
  have ho : Weil.Over i B P := by
    rw [Weil.Over,hc]
    exact ⟨⟨B.property.1,B.property.2.1,Subset.rfl⟩,fun _ hb _ ↦ hb.2.2⟩
  rw [← Weil.restrict_eq i (example_2_31_i g) (example_2_31_i h) _ ho,
    restrict_ideal i h g hd hs e]

theorem lift_product {a b : Sections R.space U} (ha : Regular R a) (hb : Regular R b) :
    liftUnit (regular_mul ha hb) = liftUnit ha * liftUnit hb :=
  Units.ext (map_mul (Fractions.incl R U) a b)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
