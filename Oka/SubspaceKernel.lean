module

public import Oka.SubspaceVanishing

/-! The kernel of global restriction is the saturation of the product by the vanishing ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (h : AnalyticSubset B E) (hs : Coherent S (SheafOfModules.unit S))
variable (k : Coherent S M)

abbrev vanishingProduct (M : SheafOfModules.{0} S) (E : Set Y) :=
  zeroIdeal D E • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤))

abbrev relations (M : SheafOfModules.{0} S) (E : Set Y) :=
  Saturation.saturate (vanishingProduct D M E)

include H h hs k

theorem kernel_global (s : Sec M ⊤) :
    restrict D c E s = 0 ↔ s ∈ relations D M E := by
  rw [restrict_exact,relations,Saturation.mem D c _ (Convexity.atlas_of_stein H) k]
  constructor
  · intro e y
    let _ := structureAt c M y
    refine (show Saturation.localSpan c (vanishingProduct D M E) y = _
      from multiples D c H h hs k y).ge ?_
    by_cases hy : y ∈ E
    · exact e ⟨y,hy⟩
    · rw [exterior D h.closed y hy,Submodule.top_smul]
      exact Submodule.mem_top
  · intro e p
    let _ := structureAt c M p.val
    exact (multiples D c H h hs k p.val).le (e p.val)

theorem kernel_eq_global :
    LinearMap.ker (action (unit D c M E) ⊤) = relations D M E := by
  ext s
  exact kernel_global D c H h hs k s
end Oka.Grauert.Restriction
