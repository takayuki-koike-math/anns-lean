module

public import Oka.AnalyticSetsVanishing

/-! On Stein spaces the two operators are mutually inverse between analytic subsets and radical saturated ideals. The analytic closure of any subset is recovered from its vanishing ideal. -/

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

theorem anti {E Z : Set Y} (i : E ⊆ Z) : zeroIdeal D Z ≤ zeroIdeal D E :=
  fun _ h y hy => h y (i hy)

theorem opposite {I J : Ideal (Coeff S ⊤)} (i : I ≤ J) : zeros D J ⊆ zeros D I :=
  fun y hy => (in_zeros D I y).mpr (fun g hg => (in_zeros D J y).mp hy g (i hg))

theorem galois : E ⊆ zeros D I ↔ I ≤ zeroIdeal D E :=
  ⟨fun h g hg y hy => (in_zeros D I y).mp (h hy) g hg,
    fun h y hy => (in_zeros D I y).mpr (fun _ hg => h hg y hy)⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hs : Coherent S (SheafOfModules.unit S))
variable (H : IsStein B)
include b c H hs

theorem closure_eq_zeros : closureSet B E = zeros D (zeroIdeal D E) := by
  apply Subset.antisymm (closure_le (analytic D b _) ((galois D _).mpr le_rfl))
  intro p hp
  apply mem_iInter.mpr
  intro Z
  have h := opposite D (anti D Z.property.2) hp
  rwa [zeros_zeroIdeal D b c hs H Z.property.1] at h

theorem fixed_sets :
    E = zeros D (zeroIdeal D E) ↔ AnalyticSubset B E := by
  rw [← closure_eq_zeros D b c hs H,eq_comm,fixed b]

def Good (I : Ideal (Coeff S ⊤)) : Prop :=
  let _ := Adic.ring D
  I.IsRadical ∧ sat I = I

theorem good (h : AnalyticSubset B E) : Good D (zeroIdeal D E) :=
  (fixed_ideal D b c _ hs H).mp (by rw [zeros_zeroIdeal D b c hs H h])

def correspondence :
    {E : Set Y // AnalyticSubset B E} ≃o
      OrderDual {I : Ideal (Coeff S ⊤) // Good D I} where
  toFun E := OrderDual.toDual ⟨zeroIdeal D E.val,good D b c hs H E.property⟩
  invFun I := ⟨zeros D (OrderDual.ofDual I).val,analytic D b _⟩
  left_inv E := Subtype.ext (zeros_zeroIdeal D b c hs H E.property)
  right_inv I := Subtype.ext ((fixed_ideal D b c _ hs H).mpr (OrderDual.ofDual I).property).symm
  map_rel_iff' := by
    intro E Z
    change zeroIdeal D Z.val ≤ zeroIdeal D E.val ↔ E.val ⊆ Z.val
    rw [← galois,zeros_zeroIdeal D b c hs H Z.property]
end Oka.Grauert.AnalyticSets
