module

public import ANNS.ChapterIII.OhsawaLargeLocal

/-! # ANNS III.2.192. Normal growth near every boundary point, with chart transport. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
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

theorem direction_shift (d : A.RealCAt ∞ φ x) (ha : A.Admits ⟨n,a⟩) (u : x ∈ a.source)
    (e : τ * Q (b.matrixIn g.val a (a x)) v < Q (Strict.matrix (φ ∘ a.symm) (a x)) v) :
    τ * Q (g.val x) (shift a (b.coord x) x v) <
      Q (levi b φ x) (shift a (b.coord x) x v) := by
  rw [metric_shift g ha u (b.admitted x) (b.mem x),b.matrix_self,
    Q_shift d ha u (b.admitted x) (b.mem x)] at e
  exact e

theorem Equation.normal (d : Equation A Ω ρ) (e : x ∈ ∂₀ Ω) (τ : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ Ω → Large g (profile ∘ ρ) τ y := by
  let a := b.coord x
  have ha : A.Admits ⟨n,a⟩ := b.admitted x
  have u := b.mem x
  have i := real_near_coord (d.signed x e).smooth ha u
  have j : (ρ ∘ a.symm) (a x) = 0 := by rw [Function.comp_apply,a.left_inv u,d.zero e]
  obtain ⟨v,hv⟩ := del_onto (coord_smooth (d.smooth x trivial) ha u |>.differentiableAt
    (by simp)) (d.regular e ha u) 1
  have h := direction_large i j (g.property.2 _ ha _ (a.map_source u))
    (Or.inl (by rw [hv];exact one_ne_zero) : del (ρ ∘ a.symm) (a x) v ≠ 0 ∨ _) τ
  have l : Tendsto (fun y => (a y,v)) (𝓝 x) (𝓝 (a x,v)) :=
    (a.continuousAt u).tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [l.eventually h,a.open_source.mem_nhds u] with y hy m t
  have q : Thin ((ρ ∘ a.symm) (a y)) := by rw [Function.comp_apply,a.left_inv m];exact d.thin _ t
  exact ⟨_,direction_shift g (d.real_comp t Hartogs.profile_smooth) ha m (hy q)⟩

theorem Large.inside (h : Large g φ τ x) (i : x ∈ Ω) :
    Large (openMetric g Ω) (Hartogs.inside Ω φ) τ ⟨x,i⟩ := by
  obtain ⟨v,e⟩ := h
  refine ⟨v,?_⟩
  rw [levi_inside]
  exact e

end ANNS.ChapterIII.Ohsawa.Hartogs
