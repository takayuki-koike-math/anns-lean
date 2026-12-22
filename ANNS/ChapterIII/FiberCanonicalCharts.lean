module

public import ANNS.ChapterIII.FiberSerreTwist

/-! # ANNS III.2.178, (241). Translation charts give the trivial canonical class on the given ringed space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Elliptic

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open Filter ComplexTangent HolBundle Serre
open ANNS.NonnegativeCohomology
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} (b : B.Pure 1)

theorem cech_zero {Y : RingedSpace.{0}} (L : Descent.Atlas Y)
    (h : ∀ i j (W : Opens Y) (hi : W ≤ L.U i) (hj : W ≤ L.U j), L.g i j hi hj = 1) :
    L.cech = 0 := by
  have g : L.a = 0 := by
    funext t
    obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext l;fin_cases l <;> rfl⟩
    let W := meet L.U ![i,j]
    have hi : W ≤ L.U i := fun _ hx => hx 0
    have hj : W ≤ L.U j := fun _ hx => hx 1
    have q : edge (units Y).obj L.U L.a i j hi hj = L.a ![i,j] := res_id _ _
    change L.a ![i,j] = 0
    rw [← q]
    apply (unitSection Y W).injective
    rw [map_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact h i j W hi hj
  have e : cl L.a L.closed = 0 := (cl_zero_iff L.a L.closed).mpr ⟨0,(map_zero _).trans g.symm⟩
  unfold Descent.Atlas.cech
  rw [e,map_zero]

theorem canonical_of_det (h : ∀ p q x, x ∈ (b.coord p).source → x ∈ (b.coord q).source →
    (Jacobian.hol ((b.coord p).symm.trans (b.coord q)) (b.coord p x)).det = 1) :
    CanonicalZero b := by
  apply (remark_3_104 _).injective
  rw [map_zero]
  refine (remark_3_104_apply (Tangent.canonical b).rank
    (Tangent.canonical b).data.frames.line).trans (cech_zero _ ?_)
  intro p q W hp hq
  apply Subtype.ext
  funext y
  exact (Tangent.canonical_cech b p q hp hq y).trans (h p q y (hp y.property) (hq y.property))

def Translations : Prop :=
  ∀ p q x, x ∈ (b.coord p).source → x ∈ (b.coord q).source →
    ∃ z : H 1, ⇑((b.coord p).symm.trans (b.coord q)) =ᶠ[𝓝 (b.coord p x)] fun y => y + z

theorem canonical_of_translations (h : Translations b) : CanonicalZero b := by
  apply canonical_of_det
  intro p q x hp hq
  obtain ⟨z,hz⟩ := h p q x hp hq
  have e : Jacobian.hol ((b.coord p).symm.trans (b.coord q)) (b.coord p x) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Jacobian.hol_mulVec,Matrix.one_mulVec]
    rw [hz.fderiv_eq]
    exact congrArg (fun f : H 1 →L[ℂ] H 1 => f (Pi.single j 1))
      ((hasFDerivAt_id (𝕜 := ℂ) (b.coord p x)).add_const z).fderiv
  rw [e,Matrix.det_one]

end ANNS.ChapterIII.FiberExpansion.Elliptic

