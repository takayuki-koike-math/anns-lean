module

public import Oka.SpanObstruction

/-! Equations for the cokernel support of a local matrix of sections, without assuming a reduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


def missing (s : I → Sec M U) : Set Y :=
  {p | ∃ hp : p ∈ U, ¬ Function.Surjective (combine c s hp)}

theorem missing_eq (s : I → Sec M U) {v : J → Sec M U} (hv : Generates M v) :
    missing c s = ⋃ l, outside c s (v l) := by
  ext y
  simp only [missing,outside,Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨hy,hn⟩
    by_contra! h
    let _ := structureAt c M y
    have he : Submodule.span (stalk S y) (Set.range (germs c v hy)) ≤
        LinearMap.range (combine c s hy) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l,rfl⟩
      exact h l hy
    have ht : Submodule.span (stalk S y) (Set.range (germs c v hy)) = ⊤ :=
      germs_generate c hv hy
    exact hn (LinearMap.range_eq_top.mp (top_unique (ht.ge.trans he)))
  · rintro ⟨l,hy,he⟩
    exact ⟨hy,fun h => he (h _)⟩

include D b in
theorem missing_equations (hM : Coherent S M) (s : I → Sec M U)
    {v : J → Sec M U} (hv : Generates M v) (hp : p ∈ U) :
    EquationsAt B (missing c s) p := by
  rw [missing_eq c s hv]
  exact EquationsAt.finite_union (fun l => outside_equations D c b hM s (v l) hp)

def coefficientSupport (a : Coeff S U) := {p | ∃ hp : p ∈ U, StalkRing.germ S hp a ≠ 0}

theorem unit_zero (a : Coeff S U) (hp : p ∈ U) :
    ComplexStalk.germ c (SheafOfModules.unit S) hp a = 0 ↔ StalkRing.germ S hp a = 0 := by
  constructor
  · intro e
    obtain ⟨V,hv,i,h⟩ := ComplexStalk.vanishes e
    rw [← StalkRing.restrict S i hv,show ρ S i a = 0 from h,map_zero]
  · intro e
    obtain ⟨V,hv,i,h⟩ := StalkRing.vanishes e
    rw [← at_res c i hv,show rst (SheafOfModules.unit S) i a = 0 from h,at_zero]

include D b c in
theorem coefficient_equations (hS : Coherent S (SheafOfModules.unit S)) (a : Coeff S U)
    (hp : p ∈ U) : EquationsAt B (coefficientSupport a) p := by
  let v : Empty → Sec (SheafOfModules.unit S) U := Empty.elim
  have e : coefficientSupport a = outside c v a := by
    ext y
    simp only [outside,coefficientSupport,Set.mem_ofPred_eq]
    refine exists_congr fun hy => ?_
    apply not_congr
    rw [← unit_zero c a hy]
    constructor
    · intro h
      exact ⟨0,(map_zero _).trans h.symm⟩
    · rintro ⟨w,h⟩
      rw [Subsingleton.elim w 0,map_zero] at h
      exact h.symm
  rw [e]
  exact outside_equations D c b hS v a hp

end Oka.Grauert.LocalRank
