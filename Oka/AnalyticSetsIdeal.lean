module

public import Oka.AnalyticSetsNull
public import Oka.SaturationDenominator

/-! Saturation of a global ideal and its pointwise description by extending ideals to the analytic local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable (I J : Ideal (Coeff S ⊤)) (g : Coeff S ⊤)

abbrev family : I → Coeff S ⊤ := Subtype.val

abbrev zeros := zeroSet D (family I)

abbrev sat : Ideal (Coeff S ⊤) := Saturation.saturate (M := SheafOfModules.unit S) I

abbrev ext (p : Y) := Ideal.map (global S p) I

theorem family_span : ideal (family I) = I := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact g.property
  exact fun g hg => Ideal.subset_span ⟨⟨g,hg⟩,rfl⟩

theorem ext_eq (p : Y) : ext I p = idealAt (family I) p := by
  rw [← germ_ideal,family_span]

theorem zeros_iff (p : Y) : p ∈ zeros D I ↔ ext I p ≤ maximal D p := by
  rw [ext_eq]
  exact at_zero D (family I) trivial

theorem module_iff (p : Y) (x : stalk S p) :
    x ∈ ext I p ↔ unitEquiv c p x ∈
      Saturation.localSpan (M := SheafOfModules.unit S) c I p := by
  rw [ext_eq]
  exact mem_unit c (family I) trivial x

theorem module_global (p : Y) :
    global S p g ∈ ext I p ↔ JetInterpolation.atPoint c (SheafOfModules.unit S) p g ∈
      Saturation.localSpan (M := SheafOfModules.unit S) c I p := by
  rw [module_iff c,unitEquiv_global]

theorem le_sat : I ≤ sat I := Saturation.unit (M := SheafOfModules.unit S) I

theorem sat_sat : sat (sat I) = sat I := Saturation.idempotent (M := SheafOfModules.unit S) I

variable (hs : Coherent S (SheafOfModules.unit S))
include D c b hs

theorem mem_sat : g ∈ sat I ↔ ∀ p, global S p g ∈ ext I p := by
  simp_rw [module_global c]
  exact Saturation.mem (M := SheafOfModules.unit S) D c I b hs g

theorem ext_sat (p : Y) : ext (sat I) p = ext I p := by
  ext x
  rw [module_iff c,module_iff c]
  change unitEquiv c p x ∈ Saturation.localSpan c
    (Saturation.saturate (M := SheafOfModules.unit S) I) p ↔ _
  rw [Saturation.same_span (M := SheafOfModules.unit S) D c I b hs p]
end Oka.Grauert.AnalyticSets
