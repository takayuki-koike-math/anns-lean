module

public import Oka.TraceOverStalkForget
public import Oka.RingedArrowSemilinear

/-! Compatibility of the point map with the semilinear arrow on stalks of modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Ringed.Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

theorem forget_naturality (z : G c M (f x)) :
    point f (forget σ v) x (forgetStalk c M (f x) z) =
      forgetStalk d N x (Ringed.stalkMap σ c d x v z) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [forget_germ,Ringed.on_germ,forget_germ]
  exact point_germ f (forget σ v) x hu s

theorem point_iff :
    Function.Bijective (point f (forget σ v) x) ↔
      Function.Bijective (Ringed.stalkMap σ c d x v) := by
  have a := forget_bijective c M (f x)
  have b := forget_bijective d N x
  constructor
  · intro k
    constructor
    · intro m n e
      exact a.1 (k.1 (by rw [forget_naturality σ c d,e,forget_naturality σ c d]))
    · intro m
      obtain ⟨t,ht⟩ := k.2 (forgetStalk d N x m)
      obtain ⟨z,rfl⟩ := a.2 t
      exact ⟨z,b.1 ((forget_naturality σ c d x v z).symm.trans ht)⟩
  · intro k
    constructor
    · intro m n e
      obtain ⟨m,rfl⟩ := a.2 m
      obtain ⟨n,rfl⟩ := a.2 n
      rw [forget_naturality σ c d,forget_naturality σ c d] at e
      exact congrArg _ (k.1 (b.1 e))
    · intro m
      obtain ⟨t,rfl⟩ := b.2 m
      obtain ⟨z,rfl⟩ := k.2 t
      exact ⟨_,forget_naturality σ c d x v z⟩

theorem module_iso {Z : Set X} {W : Set Y} (t : MapsTo f Z W)
    (j : Topology.IsInducing (cut f t)) (s : Function.Surjective (cut f t))
    (e : ∀ z : Z, Function.Bijective (Ringed.stalkMap σ c d z.val v)) :
    IsIso (move f (forget σ v) t) :=
  move_iso _ _ t j s (fun z => (point_iff σ c d z.val v).mpr (e z))
end Oka.Grauert.TraceOver
