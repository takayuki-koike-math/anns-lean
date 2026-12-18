module

public import Oka.RingedAnalyticChart

/-! The unique complex character gives continuous point evaluations on every open subset. -/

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
variable (b : LocallyAnalytic S c)

def residue (y : Y) : stalk S y →+* ℂ := (b.exists_unique y).choose

theorem residue_scalar (y : Y) (z : ℂ) : b.residue y (global S y (c z)) = z :=
  (b.exists_unique y).choose_spec.1 z

theorem residue_unique (y : Y) (r : stalk S y →+* ℂ) (h : ∀ z, r (global S y (c z)) = z) :
    r = b.residue y := (b.exists_unique y).choose_spec.2 r h

theorem residue_chart (i : OpenChart τ) (a : ComplexMap τ K.scalars c) (x : K) :
    b.residue (j x) = (K.residue x).comp (scalar τ x) :=
  unique_on_chart i a x _ (b.residue_scalar _)

def value (y : P) : Coeff S P →+* ℂ := (b.residue y.val).comp (germ S y.property)

theorem value_chart (i : OpenChart τ) (a : ComplexMap τ K.scalars c)
    (s : Coeff S P) (x : pre j P) :
    b.value ⟨j x,x.property⟩ s = K.A.ev x (K.T.map _ (pull τ P s)) := by
  change b.residue (j x) (germ S _ s) = _
  rw [b.residue_chart i a,RingHom.comp_apply,scalar_germ]
  exact eval_germ K.T x.property _

theorem continuous (s : Coeff S P) : Continuous (fun y : P => b.value y s) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y,hy⟩
  obtain ⟨K,j,τ,i,a,x,rfl⟩ := b y
  let k : pre j P → P := fun z => ⟨j z,z.property⟩
  have e : Topology.IsOpenEmbedding k := by
    apply (P.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff k).mp
    exact i.embedding.comp (pre j P).isOpen.isOpenEmbedding_subtypeVal
  have t : (fun y : P => b.value y s) ∘ k =
      fun z : pre j P => K.A.ev z (K.T.map _ (pull τ P s)) :=
    funext (b.value_chart i a s)
  exact (e.continuousAt_iff (x := ⟨x,hy⟩) (g := fun y : P => b.value y s)).mp
    ((t.symm ▸ K.A.cont (K.T.map _ (pull τ P s)) :
      Continuous ((fun y : P => b.value y s) ∘ k)).continuousAt)

def evaluated : Evaluated S where
  ev := fun y => b.value y
  res i y s := congrArg (b.residue y.val) (StalkRing.restrict S i y.property s)
  continuous s := b.continuous s

theorem covered : Evaluated.Covered b.evaluated c := by
  intro y
  obtain ⟨K,j,τ,i,a,p⟩ := b y
  exact ⟨K,j,τ,⟨i,fun _ s x => (b.value_chart i a s x).symm⟩,a,p⟩
end Oka.Grauert.Ringed.LocallyAnalytic
