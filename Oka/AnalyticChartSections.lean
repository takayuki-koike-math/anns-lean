module

public import Oka.GermFamilyUnique
public import Oka.RegularHom
public import Oka.AnalyticGermPull

/-! Recognizing local sections among arbitrary families of germs without restrictions on their values outside the neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize RegularSequence AnalyticGerm
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {D : Functions Z}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {x : X} {y : Y} {z : Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {T : Thickening R A} {E : Thickening S B}
variable {P : Opens X} {U : Opens Y}

/-- Only the restriction of the family to a neighbourhood of the point matters. -/
def SectionAt (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (x : X)
    (v : ∀ t : X, stalk R t) : Prop :=
  ∃ (P : Opens X) (_ : x ∈ P) (a : Coeff R P),
    ∀ (y : X) (h : y ∈ P), germ R h a = v y

variable {u v : ∀ t : X, stalk R t}

theorem SectionAt.congr (h : SectionAt R x u) (e : ∀ᶠ t in 𝓝 x, u t = v t) :
    SectionAt R x v := by
  obtain ⟨P,hp,a,ha⟩ := h
  obtain ⟨W,k,w,t⟩ := mem_nhds_iff.mp e
  let Q := P ⊓ (⟨W,w⟩ : Opens X)
  have i : Q ≤ P := inf_le_left
  exact ⟨Q,⟨hp,t⟩,ρ R i a,fun y hy =>
    (StalkRing.restrict R i hy a).trans ((ha y (i hy)).trans (k hy.2))⟩

theorem SectionAt.eq (h : SectionAt R x u) (k : SectionAt R x v)
    (e : u x = v x) : ∀ᶠ y in 𝓝 x, u y = v y := by
  obtain ⟨P,hp,a,ha⟩ := h
  obtain ⟨Q,hq,b,hb⟩ := k
  obtain ⟨W,t,i,j,l⟩ := StalkRing.common ((ha x hp).trans (e.trans (hb x hq).symm))
  filter_upwards [W.isOpen.mem_nhds t] with y hy
  have s := congrArg (germ R hy) l
  rw [StalkRing.restrict,StalkRing.restrict,ha,hb] at s
  exact s

theorem SectionAt.pull {w : ∀ t : Y, stalk S t} (u : Layers.Lift T E g)
    (h : SectionAt S (f x) w) :
    SectionAt R x (fun t => pullAt u t (w (f t))) := by
  obtain ⟨U,hx,a,ha⟩ := h
  refine ⟨pre f U,hx,Transfer.pull u.σ U a,fun y hy => ?_⟩
  exact (pullAt_germ u y (show f y ∈ U from hy) a).symm.trans
    (congrArg (pullAt u y) (ha (f y) hy))

def value (A : Functions X) (x : X) (v : X → ℂ) : baseStalk A x :=
  if h : Hol A x v then (of_hol h).choose else 0

theorem rep_value {v : X → ℂ} (h : Hol A x v) : Rep A (value A x v) v := by
  rw [value,dite_eq_left h]
  exact (of_hol h).choose_spec

theorem value_eq {v : X → ℂ} {r : baseStalk A x} (h : Rep A r v) : value A x v = r :=
  (rep_value h.hol).unique h

theorem section_value {v : X → ℂ} (h : Hol A x v) :
    SectionAt A.R x (fun t => value A t v) := by
  obtain ⟨P,hx,s,k⟩ := h
  exact ⟨P,hx,s,fun _ hy => (value_eq ⟨P,hy,s,rfl,k⟩).symm⟩

theorem nearby {v : X → ℂ} (h : Hol A x v) : ∀ᶠ t in 𝓝 x, Hol A t v := by
  obtain ⟨P,hx,s,k⟩ := h
  filter_upwards [P.isOpen.mem_nhds hx] with t ht
  exact ⟨P,ht,s,k⟩
end Oka.Grauert.AnalyticChart
