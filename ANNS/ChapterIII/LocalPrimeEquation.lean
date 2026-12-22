module

public import ANNS.ChapterIII.SectionLelong
public import ANNS.ChapterIII.LocalSiuPotential

/-! # ANNS III.2.103. Local reduced equations in the prescribed coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}

/-- Local equation as a function, with its section and the unit comparison at every stalk. -/
def Cuts (h : IsComplexManifold R) (P : Component R) (U : Opens R.space) (u : R.space → ℂ) :=
  ∃ f : Sections R.space U,(∀ z : U,R.value z f = u z.val) ∧
    ∀ z : U,Associated ((equation h P).germ z.val) (germAt R z.property f)

theorem cuts_near (h : IsComplexManifold R) (P : Component R) (x : R.space) :
    ∃ U : Opens R.space,x ∈ U ∧ ∃ u,Cuts h P U u := by
  obtain ⟨U,hx,f,hf⟩ := (equation h P).local_eq x
  exact ⟨U,hx,fun y ↦ if hy : y ∈ U then R.value (U := U) ⟨y,hy⟩ f else 0,f,
    fun z ↦ by simp only [dite_eq_left z.property],hf⟩

theorem Cuts.zero (hu : Cuts h P U u) (hx : x ∈ U) : u x = 0 ↔ x ∈ P.val := by
  obtain ⟨f,he,hf⟩ := hu
  rw [← equation_zeros h,← he ⟨x,hx⟩]
  exact (value_zero_iff hf ⟨x,hx⟩).symm

theorem Cuts.analytic (hu : Cuts h P U u) (a : h.chart.atlas.Pure n) (q : R.space) :
    AnalyticOnNhd ℂ (u ∘ (a.coord q).symm) (region ⟨n,a.coord q⟩ U) := by
  obtain ⟨f,he,_⟩ := hu
  intro z hz
  obtain ⟨ha,_⟩ := in_param (h := h) (a := a) (q := q) (U := U)
    (⟨z,hz.1⟩ : domain h a q) hz.2 f u he
  exact ha

theorem Cuts.valid (hu : Cuts h P U u) (a : h.chart.atlas.Pure n) :
    Atlas.Potential.Valid h.chart.atlas U (Poles.single ∘ u) := by
  constructor
  · intro x hx
    exact (psh_iff (a.admitted x) (a.mem x)).mpr
      ⟨_,(region ⟨n,a.coord x⟩ U).isOpen,mem_coords (a.mem x) hx,
        Poles.log_psh (region ⟨n,a.coord x⟩ U).isOpen (hu.analytic a x)⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  by_contra he
  apply equation_ne h P x
  apply (interior_zeros h).mp
  rw [equation_zeros h,mem_interior_iff_mem_nhds]
  filter_upwards [not_frequently.mp he,U.isOpen.mem_nhds hx] with y hy hy'
  apply (hu.zero hy').mp
  by_contra hn
  exact hy (show (Poles.single ∘ u) y ≠ ⊥ by
    rw [Function.comp_apply,Poles.single,ite_eq_right hn]
    exact WithBot.coe_ne_bot)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
