module

public import Oka.TraceRadicalCofinality

/-! The direction of maps of completions is contravariant in the germ of the zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRadical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceContinuity
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {I : Type}
variable (p : Y) (D : Thickening S B) (b : Atlas B) {Q : Ideals S} (l : Local P) (t : Local Q)

include l t b

theorem geometric : Refines D p P Q ↔ ∀ᶠ y in 𝓝 p, y ∈ zeros Q → y ∈ zeros P := by
  constructor
  · intro j
    have k := (refines_iff p D b).mp j
    rw [t.radical_eq D b] at k
    obtain ⟨U,hp,I,fI,v,h⟩ := l p
    have a := Filter.eventually_all.mpr fun i : I =>
      (Components.along_iff D hp (v i)).mp (k (h.mem hp i))
    filter_upwards [a,U.isOpen.mem_nhds hp] with y hy hu hq
    exact (h.zeros_iff D b y hu).mpr fun i => hy i hu hq
  intro j
  rw [radical_iff p D b,l.radical_eq D b,t.radical_eq D b]
  intro x hx
  obtain ⟨U,_,hp,v,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [Components.along_iff D hp] at hx ⊢
  filter_upwards [j,hx] with y hy h hu hq
  exact h hu (hy hq)

theorem both :
    Refines D p P Q ∧ Refines D p Q P ↔ ∀ᶠ y in 𝓝 p, y ∈ zeros P ↔ y ∈ zeros Q := by
  rw [geometric p D b l t,geometric p D b t l]
  exact ⟨fun h => (h.1.and h.2).mono fun _ e => ⟨e.2,e.1⟩,
    fun h => ⟨h.mono fun _ e => e.mpr,h.mono fun _ e => e.mp⟩⟩
end Oka.Grauert.TraceRadical
