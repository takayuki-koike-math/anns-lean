module

public import Oka.IdealBaseTheorem

/-! The support of a finite type quotient is contained in the zero locus. On pullback this is the topological inverse image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {D : Thickening S B} (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

theorem part_top (M : SheafOfModules.{0} S) (e : P p = ⊤) :
    part c P M p = ⊤ := by
  let _ := structureAt c M p
  change P p • (⊤ : Submodule (stalk S p) (G c M p)) = ⊤
  rw [e,Submodule.top_smul]

theorem Presents.support {v : M ⟶ N} (h : Presents c P v) (hN : N.IsFiniteType) :
    moduleSupport N ⊆ zeros P := by
  intro y hy he
  have z : ∀ x : G c N y, x = 0 := by
    intro x
    obtain ⟨w,rfl⟩ := (h.at_stalk c y).1 x
    apply (h.2 y w).mpr
    rw [part_top c M he]
    trivial
  refine Relative.off_of_germs hN (p := y) ?_ hy
  intro U hu t
  obtain ⟨W,hw,j,r⟩ := ComplexStalk.vanishes (z (ComplexStalk.germ c N hu t))
  exact ⟨W,hw,j,r⟩

variable (D) in
include D in
theorem Local.support (h : Local P) (hM : Coherent S M) :
    moduleSupport (quotient c P M) ⊆ zeros P :=
  (h.presents D c hM.1).support c (h.coherent D c hM).1

theorem part_map (v : M ⟶ N) (i : P p ≤ Q p) (x : G c M p)
    (hx : x ∈ part c P M p) : morph c p v x ∈ part c Q N p := by
  let _ := structureAt c M p
  let _ := structureAt c N p
  change x ∈ P p • (⊤ : Submodule (stalk S p) (G c M p)) at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [show morph c p v (a • y) = a • morph c p v y from act_natural c p v a y]
    exact Submodule.smul_mem_smul (i ha) (Submodule.mem_top)
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
end Oka.Grauert.IdealFamily
