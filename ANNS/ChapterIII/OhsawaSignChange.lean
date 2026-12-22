module

public import ANNS.ChapterIII.OhsawaSigned

/-! # ANNS III.2.192. Independence of the Levi inequalities from the oriented equation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2440000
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

theorem Signed.compare (d : Signed A Ω ρ x) (e : Signed A Ω σ x)
    (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source) :
    tangent (σ ∘ a.symm) (a x) = tangent (ρ ∘ a.symm) (a x) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ tangent (ρ ∘ a.symm) (a x),
      Hypersurface.form (σ ∘ a.symm) (a x) v v =
        (c:ℂ) * Hypersurface.form (ρ ∘ a.symm) (a x) v v := by
  have h := d.chart ha m
  obtain ⟨V,u,t,_,_,_,_,p,j⟩ := compare_near h (e.chart ha m) univ_mem
  have s : ∀ᶠ z in 𝓝 (a x), (ρ ∘ a.symm) z < 0 ↔ (σ ∘ a.symm) z < 0 := by
    filter_upwards [(a.tendsto_symm m).eventually (d.side.and e.side)] with z hz
    exact hz.1.symm.trans hz.2
  obtain ⟨_,_,k,i⟩ := j (a x) ⟨t,h.mem⟩
  exact ⟨k,u (a x),p s _ t,fun v hv => i v hv v hv⟩

theorem LeviGood.change (h : LeviGood b ρ x) (d : Signed A Ω ρ x)
    (e : Signed A Ω σ x) : LeviGood b σ x := by
  obtain ⟨k,c,t,i⟩ := d.compare e (b.admitted x) (b.mem x)
  intro v hv
  rw [k] at hv
  rw [i v hv]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨t.le,rfl⟩) (h v hv)

theorem LeviSome.change (h : LeviSome b ρ x) (d : Signed A Ω ρ x)
    (e : Signed A Ω σ x) : LeviSome b σ x := by
  obtain ⟨k,c,t,i⟩ := d.compare e (b.admitted x) (b.mem x)
  obtain ⟨v,hv,u⟩ := h
  refine ⟨v,k.symm ▸ hv,?_⟩
  rw [i v hv]
  exact mul_pos (Complex.pos_iff.mpr ⟨t,rfl⟩) u

theorem LeviBoundary.apply (h : LeviBoundary b Ω) (d : Signed A Ω ρ x) :
    LeviGood b ρ x := by
  obtain ⟨_,e,t⟩ := h x d.edge
  exact t.change e d

theorem PositivePoint.apply (h : PositivePoint b Ω)
    (d : ∀ x ∈ ∂₀ Ω, Signed A Ω ρ x) :
    ∃ x ∈ ∂₀ Ω, LeviSome b ρ x := by
  obtain ⟨x,σ,s,t⟩ := h
  exact ⟨x,s.edge,t.change s (d x s.edge)⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
