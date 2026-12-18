module

public import Oka.RingedAnalyticStructure
public import Oka.EvaluatedThick

/-! Any morphism of the structure sheaves preserving complex scalars is local on stalks and induces a holomorphic map on the reductions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.LocallyAnalytic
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
variable (a : LocallyAnalytic R d) (b : LocallyAnalytic S c) (m : ComplexMap σ d c)

include m in
theorem residue_map (x : X) (s : stalk S (f x)) :
    a.residue x (scalar σ x s) = b.residue (f x) s := by
  have k : (a.residue x).comp (scalar σ x) = b.residue (f x) := by
    apply b.residue_unique
    intro z
    rw [RingHom.comp_apply,m.stalk,a.residue_scalar]
  exact DFunLike.congr_fun k s

include a b m in
theorem local_hom (x : X) : IsLocalHom (scalar σ x) := by
  constructor
  intro s h
  rw [b.unit_iff,← a.residue_map b m]
  exact (a.unit_iff _).mp h

include m in
theorem pull_value (s : Coeff S P) (x : pre f P) :
    a.value x (pull σ P s) = b.value ⟨f x,x.property⟩ s := by
  change a.residue x.val (germ R x.property _) = b.residue (f x) (germ S _ s)
  rw [← a.residue_map b m,scalar_germ]

include m in
theorem values : Evaluated.Values (Evaluated.ofThick a.thick) (Evaluated.ofThick b.thick) σ :=
  fun _ s x => a.pull_value b m s x

def hol : Grauert.Map a.functions b.functions f := (a.values b m).hol

def lift : Layers.Lift a.thick b.thick (a.hol b m) := (a.values b m).lift

theorem lift_eq : (a.lift b m).σ = σ := rfl

theorem linear : AnalyticChart.Preserves (a.lift b m) d c :=
  (AnalyticChart.preserves_iff _).mpr m
end Oka.Grauert.Ringed.LocallyAnalytic
