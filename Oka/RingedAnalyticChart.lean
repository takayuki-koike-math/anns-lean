module

public import Oka.EvaluatedSpace
public import Oka.AnalyticSpaceLocal

/-! Characters on a complex ringed space with local analytic charts. No reduction, residue, or compatibility on points is part of the input. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}

/-- A morphism of sheaves of rings over the ground field. -/
def ComplexMap (σ : Arrow R S f) (d : ℂ →+* Coeff R ⊤) (c : ℂ →+* Coeff S ⊤) : Prop :=
  ∀ z : ℂ, pull σ ⊤ (c z) = d z

/-- Local isomorphisms of complex ringed spaces from analytic models. -/
def LocallyAnalytic (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y))
    (c : ℂ →+* Coeff S ⊤) : Prop :=
  ∀ y : Y, ∃ (K : AnalyticSpace) (j : TopCat.of K ⟶ TopCat.of Y)
    (τ : Arrow K.R S j), OpenChart τ ∧ ComplexMap τ K.scalars c ∧ y ∈ Set.range j

theorem ComplexMap.stalk (h : ComplexMap σ d c) (x : X) (z : ℂ) :
    scalar σ x (global S (f x) (c z)) = global R x (d z) := by
  rw [scalar_global,h z]

namespace LocallyAnalytic

theorem unique_on_model (x : K) (r : K.LocalRing x →+* ℂ)
    (k : ∀ z, r (K.scalarAt x z) = z) : r = K.residue x := by
  apply RingHom.ext
  intro a
  by_contra t
  have u : IsUnit (a - K.scalarAt x (r a)) :=
    (StalkRing.unit_iff K.T K.atlas _).mpr (by
      rw [map_sub,K.residue_scalar]
      exact sub_ne_zero.mpr (Ne.symm t))
  have v := u.map r
  rw [map_sub,k,sub_self] at v
  exact not_isUnit_zero v

theorem unique_on_chart (i : OpenChart τ) (a : ComplexMap τ K.scalars c)
    (x : K) (r : stalk S (j x) →+* ℂ) (k : ∀ z, r (global S (j x) (c z)) = z) :
    r = (K.residue x).comp (scalar τ x) := by
  let e := i.equiv x
  have h : r.comp e.symm.toRingHom = K.residue x := by
    apply unique_on_model
    intro z
    change r (e.symm (global K.R x (K.scalars z))) = z
    have b : e (global S (j x) (c z)) = global K.R x (K.scalars z) := a.stalk x z
    rw [← b,e.symm_apply_apply,k]
  apply RingHom.ext
  intro t
  have w := DFunLike.congr_fun h (e t)
  change r (e.symm (e t)) = _ at w
  rw [e.symm_apply_apply] at w
  exact w

theorem exists_unique (b : LocallyAnalytic S c) (y : Y) :
    ∃! r : stalk S y →+* ℂ, ∀ z, r (global S y (c z)) = z := by
  obtain ⟨K,j,τ,i,a,x,rfl⟩ := b y
  refine ⟨(K.residue x).comp (scalar τ x),?_,unique_on_chart i a x⟩
  intro z
  rw [RingHom.comp_apply,a.stalk]
  exact K.residue_scalar x z

end LocallyAnalytic
end Oka.Grauert.Ringed
