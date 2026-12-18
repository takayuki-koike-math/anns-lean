module

public import Oka.FiniteCoverArrows

/-! A kernel missing the fibre has zero Čech terms near the base point. Proper support gives one open set for every term. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (Ω : I → Opens X) (l : List I) (p : Y)

theorem term_zero (j : ℕ) (h : ZeroOn M (pre f V)) : ZeroOn (term u Ω l M j) V := by
  intro W i x
  cases j with
  | zero =>
    have e : 𝟙 (term u Ω l M 0) = 0 :=
      (isZero_zero (SheafOfModules.{0} S)).eq_of_src _ _
    exact congrArg (fun a => action a W x) e
  | succ j =>
    funext t
    exact h ((area_le (Ω := Ω) (U := pre f W) t).trans (pre_le f i)) _

theorem terms_off [T2Space Y] [LocallyCompactSpace Y]
    (hf : ProperSupport f M) (hp : p ∉ f '' moduleSupport M) (j : ℕ) :
    Subsingleton (G c (term u Ω l M j) p) := by
  apply Principal.off_stalk
  let V : Opens Y := ⟨(f '' moduleSupport M)ᶜ,hf.closed_image.isOpen_compl⟩
  have hz : ZeroOn M (pre f V) :=
    ZeroOn.mono (zero_off M) (show pre f V ≤ offSupport M by
      intro x hx h
      exact (show f x ∉ f '' moduleSupport M from hx) ⟨x,h,rfl⟩)
  exact fun h => h ⟨V,hp,term_zero u Ω l j hz⟩

variable {Ω l}
theorem GoodCover.bijective [T2Space Y] [LocallyCompactSpace Y]
    (r : GoodCover R B f Ω l) (b : Atlas B) (e : M ⟶ N) [Epi e]
    (hk : Coherent R (kernel e)) (hf : ProperSupport f (kernel e))
    (hp : p ∉ f '' moduleSupport (kernel e)) (j : ℕ) :
    Function.Bijective (push u c Ω l p e j) := by
  let Z := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have he : Z.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (kernel.ι e))) (inferInstanceAs (Epi e))
  have a := r.short u c p b he hk j
  refine ⟨?_,a.onto⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (a.exact x).mp hx
  rw [(terms_off u c Ω l p hf hp j).elim y 0,map_zero]
end Oka.Grauert.Perfect
