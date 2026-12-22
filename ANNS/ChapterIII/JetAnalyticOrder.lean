module

public import ANNS.ChapterIII.JetNormalDivision

/-! # ANNS V.4.8. Holomorphic divisibility in a normal coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable {w f g : X → ℂ}

theorem good_mul (hf : A.Good f x) (hg : A.Good g x) :
    A.Good (fun y => f y * g y) x := AnalyticAt.mul hf hg

theorem good_pow (hf : A.Good f x) (k : ℕ) :
    A.Good (fun y => f y ^ k) x := AnalyticAt.pow hf _

theorem good_sub (hf : A.Good f x) (hg : A.Good g x) :
    A.Good (fun y => f y - g y) x := AnalyticAt.sub hf hg

theorem good_add (hf : A.Good f x) (hg : A.Good g x) :
    A.Good (fun y => f y + g y) x := AnalyticAt.add hf hg

def DvdAt (A : Atlas X) (w : X → ℂ) (k : ℕ) (f : X → ℂ) (x : X) : Prop :=
  ∃ d : X → ℂ, A.Good d x ∧ ∀ᶠ y in 𝓝 x, f y = w y ^ k * d y

namespace DvdAt

theorem of_zero (A : Atlas X) (w : X → ℂ) (k : ℕ)
    (e : ∀ᶠ y in 𝓝 x, f y = 0) : DvdAt A w k f x :=
  ⟨fun _ => 0,analyticAt_const,e.mono fun _ h => h.trans (mul_zero _).symm⟩

theorem at_zero (h : DvdAt A w (k+1) f x) (hw : w x = 0) : f x = 0 := by
  obtain ⟨d,_,e⟩ := h
  rw [e.self_of_nhds,hw,zero_pow (Nat.succ_ne_zero k),zero_mul]

theorem congr (h : DvdAt A w k f x) (e : ∀ᶠ y in 𝓝 x, f y = g y) :
    DvdAt A w k g x := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨d,hd,(e.and he).mono fun _ ht => ht.1.symm.trans ht.2⟩

theorem lower (h : DvdAt A w m f x) (hw : A.Good w x) (hk : k ≤ m) :
    DvdAt A w k f x := by
  obtain ⟨d,hd,e⟩ := h
  refine ⟨_,good_mul (good_pow hw (m-k)) hd,?_⟩
  filter_upwards [e] with y hy
  rw [hy,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]

theorem mul (h : DvdAt A w k f x) (hg : A.Good g x) :
    DvdAt A w k (fun y => f y * g y) x := by
  obtain ⟨d,hd,e⟩ := h
  exact ⟨_,good_mul hd hg,e.mono fun y hy => (congrArg (· * g y) hy).trans (mul_assoc _ _ _)⟩

theorem sub (h : DvdAt A w k f x) (g' : DvdAt A w k g x) :
    DvdAt A w k (fun y => f y - g y) x := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,l⟩ := g'
  refine ⟨_,good_sub ha hb,?_⟩
  filter_upwards [e,l] with y ey ly
  rw [ey,ly,mul_sub]

theorem cancel {P : Patches A S J n} (hi : z ∈ P.U i)
    (hf : A.Good f z.val)
    (h : DvdAt A (P.w i) (k+1) (fun y => P.w i y * f y) z.val) :
    DvdAt A (P.w i) k f z.val := by
  obtain ⟨a,ha,e⟩ := h
  have hg := good_mul (good_pow (P.good_w hi) k) ha
  refine ⟨a,ha,?_⟩
  have hx : z.val ∈ (P.frame i).domain := P.inside i hi
  filter_upwards [(P.frame i).domain.isOpen.eventually_mem hx,hf.near,hg.near,e.eventually_nhds]
    with y hy hf' hg' he
  apply P.cancel hy hf' hg'
  exact he.mono fun v hv => by rw [hv,pow_succ',mul_assoc]

end DvdAt

end ANNS.ChapterIII.NormalJet
