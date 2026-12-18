module

public import Oka.RingedChartBasic

/-! An open chart induces isomorphisms on all stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.OpenChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}
variable (e : OpenChart σ)
include e

theorem scalar_onto (x : X) : Function.Surjective (scalar σ x) := by
  intro s
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  obtain ⟨P,k,rfl⟩ := e.image U
  obtain ⟨b,rfl⟩ := (e.sections P k).surjective a
  exact ⟨_,scalar_germ σ x (show f x ∈ P from h) b⟩

theorem scalar_inj (x : X) : Function.Injective (scalar σ x) := by
  intro s t
  obtain ⟨P,_,h,a,rfl⟩ := StalkRing.repr s (show f x ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨Q,_,k,b,rfl⟩ := StalkRing.repr t (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [scalar_germ,scalar_germ]
  intro d
  obtain ⟨U,u,l,m,g⟩ := StalkRing.common d
  obtain ⟨L,p,q,rfl⟩ := e.smaller (P := P ⊓ Q) (U := U) (fun _ h => ⟨l h,m h⟩)
  have i : L ≤ P := p.trans inf_le_left
  have j : L ≤ Q := p.trans inf_le_right
  have v : ρ S i a = ρ S j b := (e.sections L q).injective
    ((pull_res σ i a).symm.trans (g.trans (pull_res σ j b)))
  have w : f x ∈ L := u
  exact (StalkRing.restrict S i w a).symm.trans
    ((congrArg (germ S w) v).trans (StalkRing.restrict S j w b))

theorem stalk_bijective (x : X) : Function.Bijective (scalar σ x) :=
  ⟨e.scalar_inj x,e.scalar_onto x⟩

def equiv (e : OpenChart σ) (x : X) : stalk S (f x) ≃+* stalk R x :=
  RingEquiv.ofBijective (scalar σ x) (e.stalk_bijective x)
end Oka.Grauert.Ringed.OpenChart
