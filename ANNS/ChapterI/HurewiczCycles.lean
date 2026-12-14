module

public import ANNS.ChapterI.HurewiczChains
public import ANNS.ChapterI.ModuleHomologyRepresentatives

/-! # The first singular homology as classes of cycles modulo boundaries
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.AlgebraicTopology.Hurewicz

variable {X : Type u} [TopologicalSpace X] {x y z : X}

variable (X) in
theorem square_zero : (d X 0).comp (d X 1) = 0 := ModuleCat.hom_ext_iff.mp ((K X).sc' 2 1 0).zero

abbrev Cycles (X : Type u) [TopologicalSpace X] := (d X 0).ker
scoped instance cyclesModule (X : Type u) [TopologicalSpace X] : Module ℤ (Cycles X) :=
  (d X 0).ker.module

abbrev Boundaries (X : Type u) [TopologicalSpace X] :=
  (DualHomology.toCycles (d X 1) (d X 0) (square_zero X)).range

abbrev H (X : Type u) [TopologicalSpace X] := Cycles X ⧸ Boundaries X

scoped instance homologyModule (X : Type u) [TopologicalSpace X] : Module ℤ (H X) :=
  Submodule.Quotient.module (Boundaries X)

def homology (X : Type u) [TopologicalSpace X] :
    IntegralSingularHomology X 1 ≃ₗ[ℤ] H X :=
  (ModuleHomologyRepresentatives.quotientIso (K X) 2 1 0
    (by simp) (by simp) _ (Iso.refl _)).toLinearEquiv

def forget (X : Type u) [TopologicalSpace X] : H X →ₗ[ℤ] Reduced X :=
  (Boundaries X).liftQ ((reduce X).comp (d X 0).ker.subtype) (by
    rintro _ ⟨a,rfl⟩
    exact reduce_d a)

theorem forget_mk (a : Cycles X) : forget X (Submodule.Quotient.mk a) = reduce X a.val := rfl

theorem forget_injective : Injective (forget X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c
  obtain ⟨a,rfl⟩ := (Boundaries X).mkQ_surjective c
  intro ha
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (d X 1).range).mp
    (show reduce X a.val = 0 from ha)
  exact (Submodule.Quotient.mk_eq_zero (Boundaries X)).mpr ⟨b,Subtype.ext hb⟩

def loopCycle (p : Path x x) : Cycles X :=
  ⟨chain p, by rw [LinearMap.mem_ker,chain_boundary,sub_self]⟩

def loopHomology (p : Path x x) : H X := Submodule.Quotient.mk (loopCycle p)

theorem forget_loop (p : Path x x) : forget X (loopHomology p) = edge p := rfl

theorem loop_surjective (x : X) : Surjective (fun p : Path x x ↦ loopClass p) := by
  intro g
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g.unop)
  exact ⟨p, congrArg (fun a ↦ MulOpposite.op (FundamentalGroup.fromPath a)) hp⟩

end ANNS.AlgebraicTopology.Hurewicz
