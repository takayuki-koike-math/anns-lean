module

public import ANNS.ChapterIII.OhsawaSignedPiece

/-! # ANNS III.2.192. A finite family of signed terms covering the closure. -/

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

theorem SmoothBoundary.part_at [T2Space X] (h : SmoothBoundary A Ω)
    (m : x ∈ closure (Ω : Set X)) :
    ∃ σ, Part A Ω σ ∧ ∀ᶠ y in 𝓝 x, Active A Ω σ y := by
  obtain ⟨ρ,l⟩ := h.local_sign m
  obtain ⟨U,u,o,m⟩ := mem_nhds_iff.mp l
  obtain ⟨r,d,k,a⟩ := point_cutoff (A:=A) (U:=⟨U,o⟩) (x:=x) m
  have t := real_mul d d
  obtain ⟨s,b⟩ := signed_product (U:=⟨U,o⟩) (ρ:=ρ) (fun _ hy => u hy) t
    (fun y hy => (k y hy).mono fun z e => by rw [Pi.mul_apply,e,zero_mul])
    (fun y => mul_self_nonneg _)
  have j : 0 < (r*r) x := by simp [a]
  exact ⟨_,s,((real_cont t).continuousAt.eventually (lt_mem_nhds j)).mono b⟩

variable {ι : Type} [Fintype ι] {u : ι → X → ℝ}

def totalSign (u : ι → X → ℝ) (x : X) := ∑ i, u i x

theorem Part.total (p : ∀ i, Part A Ω (u i)) : Part A Ω (totalSign u) := by
  refine ⟨?_,fun x h => Finset.sum_nonpos (fun i _ => (p i).inside x h),
    fun x h => Finset.sum_nonneg (fun i _ => (p i).outside x h),
    fun x h => Finset.sum_eq_zero (fun i _ => (p i).edge x h)⟩
  intro y _
  exact ContDiffAt.sum (f := fun i z => u i ((A.chart y).e.symm z))
    (𝕜:=ℝ) (n:=∞) (s:=Finset.univ) (x:=(A.chart y).e y)
    fun i _ => (p i).smooth y trivial

theorem Part.active_sum (p : ∀ i, Part A Ω (u i)) (i : ι)
    (h : Active A Ω (u i) x) : Active A Ω (totalSign u) x := by
  have a (y) (m : y ∈ Ω) : totalSign u y ≤ u i y := by
    unfold totalSign
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact add_le_of_nonpos_left (Finset.sum_nonpos fun j _ => (p j).inside y m)
  have b (y) (m : y ∉ Ω) : u i y ≤ totalSign u y := by
    unfold totalSign
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => (p j).outside y m)
  refine ⟨fun m => (a x m).trans_lt (h.1 m),fun m => ?_⟩
  exact (h.2 m).of_bounded (Part.total p).smooth one_pos
    (Eventually.of_forall fun y l => by rw [one_mul];exact a y l)
    (Eventually.of_forall fun y l => by rw [one_mul];exact b y l)
    (Part.total p).edge

theorem SmoothBoundary.defining [T2Space X] (h : SmoothBoundary A Ω)
    (k : IsCompact (closure (Ω : Set X))) :
    ∃ ρ, Part A Ω ρ ∧ ∀ x ∈ closure (Ω : Set X), Active A Ω ρ x := by
  choose u p e using fun x : closure (Ω : Set X) => h.part_at x.property
  let V (x : closure (Ω : Set X)) := interior {y | Active A Ω (u x) y}
  obtain ⟨s,t⟩ := k.elim_finite_subcover V (fun _ => isOpen_interior) (fun x m =>
    mem_iUnion.mpr ⟨⟨x,m⟩,mem_interior_iff_mem_nhds.mpr (e ⟨x,m⟩)⟩)
  have q (i : s) := p i.val
  refine ⟨_,Part.total q,fun x m => ?_⟩
  obtain ⟨i,a,r⟩ := mem_iUnion₂.mp (t m)
  exact Part.active_sum q ⟨i,a⟩ (interior_subset r)

end ANNS.ChapterIII.Ohsawa.Hartogs
