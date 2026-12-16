module

public import Oka.SupportRank
public import Oka.LocalSeparation
public import Oka.PointSupportSections

/-! Separation on a neighbourhood of the support yields interpolation in the reduced quotient sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {p : Y} {U : Opens X}


theorem separate_finite [T2Space X] (a : Atlas A) (h : E.Finite) :
    ∃ U : Opens X, E ⊆ U ∧ SeparatesOn A U := by
  choose W _ hw hs using fun x : E => a x.val ⊤ trivial
  obtain ⟨Z,hZ,he⟩ := h.t2_separation
  let B (x : E) : Opens X := W x ⊓ ⟨Z x,(hZ x).2⟩
  refine ⟨⨆ x, B x,fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hw _,(hZ _).1⟩,?_⟩
  refine SeparatesOn.disjoint (fun x => le_iSup B x) (fun _ h => Opens.mem_iSup.mp h)
    (fun x y z hx hy => Subtype.ext (he.elim_set x.property y.property z hx.2 hy.2))
    (fun x => on_part a (hs x) inf_le_left)

theorem delta_on (h : SeparatesOn A U) (i : E ⊆ U) (x : E) (s : Finset E) :
    ∃ t : Coeff A.R U, A.ev ⟨x.val,i x.property⟩ t = 1 ∧
      ∀ y ∈ s, y ≠ x → A.ev ⟨y.val,i y.property⟩ t = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,map_one _,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨t,ht,e⟩ := ih
    by_cases he : y = x
    · subst y
      exact ⟨t,ht,fun _ hv hn => e _ ((Finset.mem_insert.mp hv).resolve_left hn) hn⟩
    obtain ⟨u,hu,hv⟩ := h ⟨x.val,i x.property⟩ ⟨y.val,i y.property⟩
      (fun k => he (Subtype.ext (congrArg (fun z : U => z.val) k.symm)))
    refine ⟨t*u,by rw [map_mul,ht,hu,one_mul],fun z hz hn => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [map_mul,hv,mul_zero]
    · rw [map_mul,e z hz hn,zero_mul]

theorem interpolate_on (a : Atlas A) (h : SeparatesOn A U)
    (i : E ⊆ U) (he : E.Finite) (v : E → ℂ) :
    ∃ t : Coeff A.R U, ∀ x : E, A.ev ⟨x.val,i x.property⟩ t = v x := by
  let _ := he.fintype
  choose t ht e using fun x => delta_on h i x Finset.univ
  refine ⟨∑ x, ρ A.R le_top (a.scalars (v x)) * t x,fun x => ?_⟩
  rw [map_sum,Finset.sum_eq_single x]
  · rw [map_mul,ht,mul_one,A.res,a.ev_scalars]
  · intro y _ hy
    rw [map_mul,e y x (Finset.mem_univ x) (Ne.symm hy),mul_zero]
  · simp

theorem interpolate_carried (a : Atlas A) (h : SeparatesOn A U)
    (hZ : IsClosed Z) (hp : p ∈ V) (hc : ∀ x ∈ Z, f x ∈ V → x ∈ U) :
    Interpolates A f p Z := by
  intro E i hf he v
  let j : E ⊆ U := fun x hx => hc x (i hx) ((show f x = p from hf hx).symm ▸ hp)
  obtain ⟨t,ht⟩ := interpolate_on a h j he v
  have hs : Carries (QuotientSheaf A Z) (pre f V) U := by
    intro x hx hz
    rw [quotient_support,hZ.closure_eq] at hz
    exact hc x hz hx
  let k : pre f V ⊓ U ≤ pre f V := inf_le_left
  let l : pre f V ⊓ U ≤ U := inf_le_right
  obtain ⟨s,eq⟩ := hs.restrict.sec_onto k (action (quotientMap A Z) _ (ρ A.R l t))
  refine ⟨V,hp,s,fun x => ?_⟩
  let y : ↥(pre f V ⊓ U) := ⟨x.val,(atFibre hp ⟨x.val,hf x.property⟩).property,j x.property⟩
  have d := value_res k y (i x.property) s
  rw [eq,value_map,A.res] at d
  exact d.symm.trans (ht x)

end Oka.Grauert.SupportedFibres
