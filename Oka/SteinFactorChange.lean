module

public import Oka.SteinFactorBasis

/-! Changing coordinates by a holomorphic germ that locally recovers the original tuple. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
open Stein.Open
variable {J : Type} [Fintype J] {x : X}
variable {s : I → A.Global} {t : J → A.Global}


theorem change_coordinates (h : A.Coordinates s U) (g : (J → ℂ) → I → ℂ)
    (hg : ∀ x ∈ U, AnalyticAt ℂ g (A.tuple t x))
    (e : ∀ x ∈ U, g (A.tuple t x) = A.tuple s x) : A.Coordinates t U := by
  have tends (x : X) (hx : x ∈ U) : Tendsto g (𝓝 (A.tuple t x)) (𝓝 (A.tuple s x)) := by
    rw [← e x hx]
    exact (hg x hx).continuousAt
  constructor
  · intro x hx y hy hxy
    apply h.inj hx hy
    rw [← e x hx,← e y hy,hxy]
  · intro x hx P hP
    filter_upwards [(tends x hx).eventually (h.inverse x hx P hP)] with z hz y hy he
    exact hz _ hy ((e y hy).symm.trans (congrArg g he))
  · intro W i x hx
    obtain ⟨n,u,hu,eu⟩ := h.image W i x hx
    choose v hv ev using fun j => h.repr _ (i hx) ⊤ trivial (t j)
    have m : ∀ᶠ y in 𝓝 x, ∀ j, A.tuple t y j = v j (A.tuple s y) :=
      eventually_all.mpr fun j => (ev j).mono fun _ h => h trivial
    let F : Fin n ⊕ J → (J → ℂ) → ℂ :=
      Sum.elim (fun k z => u k (g z)) (fun j z => z j - v j (g z))
    apply join_equations F
    · rintro (k|j)
      · exact (hu k).comp_of_eq (hg x (i hx)) (e x (i hx))
      · exact ((ContinuousLinearMap.proj j : (J → ℂ) →L[ℂ] ℂ).analyticAt _).sub
          ((hv j).comp_of_eq (hg x (i hx)) (e x (i hx)))
    · filter_upwards [(tends x (i hx)).eventually (eu.and (h.inverse x (i hx) _ m))] with z hz
      constructor
      · rintro ⟨y,hy,rfl⟩ (k|j)
        · exact hz.1.mp ⟨y,hy,(e y (i hy)).symm⟩ k
        · exact sub_eq_zero.mpr ((hz.2 y (i hy) (e y (i hy)).symm j).trans
            (congrArg (v j) (e y (i hy)).symm))
      · intro H
        obtain ⟨y,hy,he⟩ := hz.1.mpr (fun k => H (.inl k))
        refine ⟨y,hy,funext fun j => ?_⟩
        exact (hz.2 y (i hy) he j).trans ((congrArg (v j) he).trans
          (sub_eq_zero.mp (H (.inr j))).symm)
  · intro x hx W hw a
    obtain ⟨u,hu,eu⟩ := h.repr x hx W hw a
    refine ⟨u ∘ g,hu.comp_of_eq (hg x hx) (e x hx),?_⟩
    filter_upwards [U.isOpen.mem_nhds hx,eu] with y hy he hyW
    exact (he hyW).trans (congrArg u (e y hy).symm)
end Oka.Grauert.SteinFactor
