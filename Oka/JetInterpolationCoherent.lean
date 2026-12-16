module

public import Oka.JetInterpolationPunctured

/-! Coherence of arbitrary discrete modifications containing a power at each stalk. There is no uniform bound on orders or ranks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (P : ∀ y, Part c M y) (d : Remmert.Isolated E) (e : ∀ y ∉ E, P y = ⊤)
variable (b : Atlas B) (hM : Coherent S M) (hP : Bounded D c P)

include d e b hM hP

theorem finite (p : Y) :
    ∃ (U : Opens Y), p ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (s : I → Sec (constrained c P) U),
      Thickening.Generates (constrained c P) s := by
  obtain ⟨W,hw,I,fI,s,hs⟩ := generating hM.1 p
  obtain ⟨V,hv,k⟩ := near c P d e (p := p)
  obtain ⟨T,j,ht,n,t,h⟩ := at_point D c b hM (inclusion c P) (show p ∈ W ⊓ V from ⟨hw,hv⟩)
  obtain ⟨U,i,hu,J,fJ,a,ha⟩ := Locality.lifted_coordinates D b ht
  obtain ⟨v,hv'⟩ := punctured D c P b hP hu
    (fun y hy => k y (j (i hy)).2) a ha ((i.trans j).trans inf_le_left) s hs
  let w := Sum.elim (fun l => rst (constrained c P) i (t l)) v
  refine ⟨U,hu,Fin n ⊕ J × I,inferInstance,w,?_⟩
  apply generates_of_germs c
  intro y hy
  by_cases hy' : y = p
  · subst y
    exact enlarge c (germs c t ht) (germs c w hu) h (fun l =>
      ⟨Sum.inl l,at_res c i hu (t l)⟩)
  exact enlarge c _ _ (hv' y hy hy') (fun l => ⟨Sum.inr l,rfl⟩)

theorem coherent : Coherent S (constrained c P) :=
  coherent_of_mono S (inclusion c P) (Thickening.finite_of (finite D c P d e b hM hP)) hM

theorem result_coherent : Coherent S (result c P) :=
  cokernel_coherent (inclusion c P) (coherent D c P d e b hM hP).1 hM
end Oka.Grauert.JetInterpolation
