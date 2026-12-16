module

public import Oka.AnalyticFrames

/-! A basis of a single coherent stalk lifts to a frame on one neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


theorem vanish_local {a : Coeff S U}
    (h : ∀ x : U, ∃ (W : Opens Y) (j : W ≤ U), x.val ∈ W ∧ ρ S j a = 0) : a = 0 := by
  choose W j hw h0 using h
  exact S.eq_of_locally_eq' W U (fun x => homOfLE (j x))
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hw ⟨y,hy⟩⟩) a 0
    (fun x => (h0 x).trans (map_zero (ρ S (j x))).symm)

theorem frame_of_vanishing (hs : Generates M s) (ht : Relators s i t) (z : W ≤ V)
    (hz : ∀ (l : J) (k : I), ρ S z (t l k) = 0) :
    Frame (fun k => rst M (z.trans i) (s k)) := by
  refine ⟨hs.cut _,?_⟩
  intro A j a ha
  have e : Equation M s ((j.trans z).trans i) a := by simpa only [Equation,rst_rst] using ha
  funext u
  apply vanish_local
  intro x
  obtain ⟨T,k,hk,b,hb⟩ := ht.2 _ (j.trans z) a e x.val x.property
  refine ⟨T,k,hk,(hb u).symm.trans ?_⟩
  apply Finset.sum_eq_zero
  intro l _
  rw [← Transfer.rr (k.trans j) z,hz,map_zero,mul_zero]

theorem frame_injective (hs : Frame s) (hp : p ∈ U) :
    Function.Injective (combine c s hp) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨V,i,hv,t,he,rfl⟩ := realize c s hp w hw le_rfl hp
  rw [hs.2 _ _ he]
  exact funext fun _ => map_zero _

theorem independent_near (hM : Coherent S M) (hs : Generates M s) (hp : p ∈ U)
    (h : Function.Injective (combine c s hp)) :
    ∃ (W : Opens Y) (j : W ≤ U), p ∈ W ∧ Frame (fun k => rst M j (s k)) := by
  obtain ⟨V,i,hv,L,fL,t,ht⟩ := relators hM s hp
  have e (l : L) : rows t hv l = 0 := h ((row_zero c ht hv l).trans (map_zero _).symm)
  choose A ha j hj using fun x : L × I =>
    StalkRing.vanishes (show StalkRing.germ S hv (t x.1 x.2) = 0 from congrFun (e x.1) x.2)
  obtain ⟨W,k,hw,m⟩ := Thickening.refine_all hv ha
  refine ⟨W,k.trans i,hw,frame_of_vanishing hs ht k ?_⟩
  intro l r
  rw [← Transfer.rr (m (l,r)) (j (l,r)),hj,map_zero]

end Oka.Grauert.LocalRank
