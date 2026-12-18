module

public import Oka.RingedChartBasic
public import Oka.ThickMap

/-! Compatibility of a reduction morphism with analytic open charts and descent of local surjectivity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}
variable {A : Functions X} {B : Functions Y} {T : Thickening R A}
variable {π : S ⟶ B.R} {g : Grauert.Map A B f}

structure ReductionChart (σ : Arrow R S f) (T : Thickening R A)
    (g : Grauert.Map A B f) (π : S ⟶ B.R) : Prop extends OpenChart σ where
  square : ∀ (P : Opens Y) (s : Coeff S P),
    T.map (pre f P) (pull σ P s) = pull g.ringMap P (ringPart π P s)

theorem reduced_inj (g : Grauert.Map A B f) (h : (P : Set Y) ⊆ Set.range f) :
    Function.Injective (pull g.ringMap P) := by
  intro s t e
  apply B.ext
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := h hy
  let z : pre f P := ⟨x,hy⟩
  exact (g.ev s z).symm.trans ((congrArg (A.ev z) e).trans (g.ev t z))

namespace ReductionChart
variable (e : ReductionChart σ T g π)
include e

theorem onto (a : Coeff B.R P) (u : f x ∈ P) :
    ∃ (Q : Opens Y) (i : Q ≤ P), f x ∈ Q ∧ ∃ b, ringPart π Q b = ρ B.R i a := by
  obtain ⟨U,i,h,s,d⟩ := T.onto (pull g.ringMap P a) x u
  obtain ⟨Q,l,q,rfl⟩ := e.smaller i
  obtain ⟨b,rfl⟩ := (e.sections Q q).surjective s
  refine ⟨Q,l,h,b,reduced_inj g q ?_⟩
  exact (e.square Q b).symm.trans (d.trans (pull_res g.ringMap l a))

theorem kernel (t : (P : Set Y) ⊆ Set.range f) (s : Coeff S P) :
    T.map (pre f P) (pull σ P s) = 0 ↔ ringPart π P s = 0 := by
  rw [e.square,← (reduced_inj g t).eq_iff (a := ringPart π P s) (b := 0),map_zero]
end ReductionChart
end Oka.Grauert.Ringed
