module

public import ANNS.ChapterIII.OhsawaTwoPlane

/-! # ANNS III.2.192. Uniform largeness on a two-plane near the point of positive boundary Levi form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2160000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}
variable {w : H n} {s : H 2}

theorem plane_large (d : Near ⊤ f z) (e : f z = 0)
    {P : H n → OneOne.Mat n} (p : NormalCoordinates.Smooth P z)
    (i : del f z v = 0) (j : del f z w ≠ 0) (l : 0 < Q (Strict.matrix f z) v) (τ : ℝ) :
    ∀ᶠ y in 𝓝 z, ∀ u : H 2, ‖u‖ = 1 → Thin (f y) →
      τ * Q (P y) (plane v w u) < Q (Strict.matrix (profile ∘ f) y) (plane v w u) := by
  let R (y : H n) (u : H 2) := Thin (f y) →
    τ * Q (P y) (plane v w u) < Q (Strict.matrix (profile ∘ f) y) (plane v w u)
  have a : ∀ᶠ y in 𝓝 z, ∀ u ∈ Metric.sphere (0:H 2) 1, R y u := by
    apply tube (P:=R) (isCompact_sphere _ _)
    intro u hu
    have h := direction_large d e p (plane_normal i j l
      (show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu)) τ
    have t : Tendsto (fun x : H n × H 2 => (x.1,plane v w x.2)) (𝓝 (z,u))
        (𝓝 (z,plane v w u)) :=
      (continuous_fst.prodMk ((plane_cont v w).comp continuous_snd)).continuousAt
    exact t.eventually h
  filter_upwards [a] with y hy u hu
  exact hy u (by simpa [Metric.mem_sphere] using hu)

theorem Equation.plane (d : Equation A Ω ρ) (e : x ∈ ∂₀ Ω)
    (q : LeviSome b ρ x) (τ : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ Ω → TwoLarge g (profile ∘ ρ) τ y := by
  let a := b.coord x
  have ha : A.Admits ⟨n,a⟩ := b.admitted x
  have u := b.mem x
  have i := real_near_coord (d.signed x e).smooth ha u
  have j : (ρ ∘ a.symm) (a x) = 0 := by rw [Function.comp_apply,a.left_inv u,d.zero e]
  have r := coord_smooth (d.smooth x trivial) ha u
  obtain ⟨w,hw⟩ := del_onto (r.differentiableAt (by simp)) (d.regular e ha u) 1
  obtain ⟨v,hv,c⟩ := q
  have l : 0 < Q (Strict.matrix (ρ ∘ a.symm) (a x)) v := by
    rw [Q_levi r]
    exact (Complex.pos_iff.mp c).1
  have h := plane_large i j (g.property.2 _ ha _ (a.map_source u))
    (v:=v) (w:=w) hv (by rw [hw];exact one_ne_zero) l τ
  filter_upwards [(a.continuousAt u).eventually h,a.open_source.mem_nhds u] with y hy m t F
  have p : Thin ((ρ ∘ a.symm) (a y)) := by rw [Function.comp_apply,a.left_inv m];exact d.thin _ t
  obtain ⟨s,zs,l⟩ := plane_kernel v w (F.comp (shift a (b.coord y) y).toLinearMap)
  refine ⟨_,l,?_⟩
  exact direction_shift g (d.real_comp t Hartogs.profile_smooth) ha m (hy s zs p)

theorem TwoLarge.inside (h : TwoLarge g φ τ x) (i : x ∈ Ω) :
    TwoLarge (openMetric g Ω) (Hartogs.inside Ω φ) τ ⟨x,i⟩ := by
  intro F
  obtain ⟨v,t,e⟩ := h F
  refine ⟨v,t,?_⟩
  rw [levi_inside]
  exact e

end ANNS.ChapterIII.Ohsawa.Hartogs
