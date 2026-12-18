module

public import Oka.FrameLaw

/-! From pointwise computations of the fibres to fixed analytic matrices on an open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}

def Computes (C : Tower S) (O : Opens Y) (n : ℕ) (h : Y → ℕ) : Prop :=
  ∀ p ∈ O, let _ := StalkRing.ring D p
    RankLaw (StalkRing.eval D p) (cochains D c C p) n (h p)

variable {D c} {C : Tower S} {h : Y → ℕ}

theorem Computes.formula (r : Computes D c C O n h)
    [Fintype I] [Fintype J] [Fintype K] (v : I → Row S J U) (w : J → Row S K U)
    (i : U ≤ O) (x : U) :
    let _ := StalkRing.ring D x.val
    Presents (cochains D c C x.val) n ⊥ (matrix D v x.property) (matrix D w x.property) →
      h x.val + (LocalRank.evaluated D v x).rank +
        (LocalRank.evaluated D w x).rank = Fintype.card J := by
  let _ := StalkRing.ring D x.val
  dsimp only
  intro s
  rw [← rank,← rank (LocalRank.evaluated D w x)]
  exact r x.val (i x.property) s (evaluation D v _) (evaluation D w _)

theorem Computes.matrices (r : Computes D c C O n h)
    (m : LocalMatrices D c C O n p) : MatricesAt B h p := by
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,w,s⟩ := m
  exact ⟨V,hv,I,J,K,fI,fJ,fK,LocalRank.relations D v,LocalRank.relations D w,
    fun x => r.formula v w i x (s x)⟩

theorem Computes.at_point (r : Computes D c C O n h) {m : ℕ}
    (hr : Coherent S (SheafOfModules.unit S)) (hc : HasModels C O)
    (hb : Bounded C m) (hp : p ∈ O) : MatricesAt B h p :=
  r.matrices (hc.matrices D c hr hb hp n)
end Oka.Grauert.Perfect
