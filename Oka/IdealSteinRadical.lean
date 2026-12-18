module

public import Oka.IdealSteinProduct

/-! The reduced zero set and radical of every locally generated ideal system, without the Stein hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

theorem Defines.zeros_iff (b : Atlas B) {s : I → Coeff S U} (h : Defines P s)
    (y : Y) (hy : y ∈ U) :
    y ∈ zeros P ↔ ∀ i, B.ev (⟨y,hy⟩ : U) (D.map U (s i)) = 0 := by
  rw [IdealFamily.zeros_iff D b,h y hy]
  exact (AnalyticSets.at_zero D s hy).symm

include D in
theorem Local.analytic (b : Atlas B) (h : Local P) : AnalyticSubset B (zeros P) := by
  apply analytic_iff_equations.mpr
  intro p
  obtain ⟨U,hp,I,fI,s,k⟩ := h p
  exact ⟨U,hp,I,fI,fun i => D.map U (s i),fun y => k.zeros_iff D b y.val y.property⟩

def radical (P : Ideals S) : Ideals S := fun p => let _ := StalkRing.ring D p; (P p).radical

theorem Local.radical_eq (b : Atlas B) (h : Local P) :
    radical D P = Components.along D (zeros P) := by
  funext p
  let _ := StalkRing.ring D p
  obtain ⟨U,hp,I,fI,s,k⟩ := h p
  ext x
  obtain ⟨V,j,hv,t,rfl⟩ := StalkRing.repr x hp
  change StalkRing.germ S hv t ∈ (P p).radical ↔ _
  rw [k.restrict j p hv,Components.along_iff D hv]
  refine (Nullstellensatz.local_iff D b hv _ t).trans ?_
  unfold Near
  apply eventually_congr
  exact Eventually.of_forall fun y =>
    forall_congr' fun hy => by rw [(k.restrict j).zeros_iff D b y hy]

theorem Local.radical_local (b : Atlas B) (h : Local P) : Local (radical D P) := by
  rw [h.radical_eq D b]
  exact IdealFamily.analytic D b (h.analytic D b)

theorem Local.zeros_radical (b : Atlas B) (h : Local P) : zeros (radical D P) = zeros P := by
  rw [h.radical_eq D b,zeros_along D (h.analytic D b).closed]
end Oka.Grauert.IdealFamily
