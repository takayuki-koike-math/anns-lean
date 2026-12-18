module

public import Oka.FlatGermRepresent

/-! Presenting an arbitrary tuple of germs using global functions on a small open base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {m : ℕ}

theorem open_equations (b : Atlas B) (z : Fin n → stalk S p) :
    let _ := StalkRing.ring D p
    ∃ (m : ℕ) (a : Fin m → Fin n → stalk S p) (_ : Equational (stalk S p) z a)
      (U : Opens Y) (hp : p ∈ U) (v : Fin n → Coeff (Open.ring U S) ⊤)
      (w : Fin m → Fin n → Coeff (Open.ring U S) ⊤),
      (∀ j, ∑ i, v i * w j i = 0) ∧
      (∀ i, StalkRing.fromOpen S U ⟨p,hp⟩ (StalkRing.global (Open.ring U S) ⟨p,hp⟩ (v i)) = z i) ∧
      ∀ j i, StalkRing.fromOpen S U ⟨p,hp⟩ (StalkRing.global (Open.ring U S) ⟨p,hp⟩ (w j i)) = a j i := by
  let _ := StalkRing.ring D p
  have := StalkRing.noetherian D b p
  obtain ⟨m,a,e⟩ := finite_equations z
  obtain ⟨U,hp,v,w,h,hv,hw⟩ := represent_equations D (b := z) (a := a) e
  refine ⟨m,a,e,U,hp,fun i => ρ S (Open.up_le U) (v i),fun j i => ρ S (Open.up_le U) (w j i),
    ?_,fun i => (StalkRing.fromOpen_global S U ⟨p,hp⟩ _).trans (congrFun hv i),
    fun j i => (StalkRing.fromOpen_global S U ⟨p,hp⟩ _).trans (congrFun (hw j) i)⟩
  intro j
  have l := congrArg (ρ S (Open.up_le U (Y := ⊤))) (h j)
  rw [map_sum,map_zero] at l
  simp only [map_mul] at l
  exact l
end Oka.Grauert.Perfect
