module

public import ANNS.ChapterIII.BumpSupports
public import Oka.AnalyticAtlas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # ANNS III.2.158. Holomorphic convexity of domains admitting lower supports -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Metric
variable {K : Set (H n)} {B : Hess n}
open Oka.Stein Oka.Grauert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Functions X} {C : Functions Y} {U V W : Opens X} {t : ℝ}

def Supported (C : Functions Y) (v : Y → ℝ) : Prop :=
  ∀ y, ∃ b : C.Global, ‖C.val b y‖ = Real.exp (v y) ∧
    ∀ z, ‖C.val b z‖ ≤ Real.exp (v z)

theorem Supported.hull {v : Y → ℝ} (u : Supported C v) {j : X → Y}
    (a : Chart A C j) {L : Set X} {p : X} (h : p ∈ A.hull L)
    (l : ∀ x ∈ L, v (j x) ≤ t) : v (j p) ≤ t := by
  obtain ⟨b,e,r⟩ := u (j p)
  obtain ⟨s,g⟩ := a.globals b
  have d := h s (Real.exp t) (fun x hx => by
    rw [g]
    exact (r _).trans (Real.exp_le_exp.mpr (l x hx)))
  rw [g,e] at d
  exact Real.exp_le_exp.mp d

theorem Supported.stein {v : Y → ℝ} (u : Supported C v) {j : X → Y}
    (a : Chart A C j) (s : IsStein C) (d : Continuous v)
    (e : range j = {y | v y < t}) : IsStein A := by
  apply a.stein s
  intro L k
  have c := a.emb.continuous
  have b : ∃ r < t, ∀ x ∈ L, v (j x) ≤ r := by
    rcases L.eq_empty_or_nonempty with rfl | l
    · exact ⟨t-1,by linarith,fun x hx => hx.elim⟩
    obtain ⟨x,_,f⟩ := k.exists_isMaxOn l (d.comp c).continuousOn
    exact ⟨v (j x),show j x ∈ {y | v y < t} from e ▸ mem_range_self x,fun _ hx => f hx⟩
  obtain ⟨r,hr,w⟩ := b
  let T := C.hull (j '' L) ∩ {y | v y ≤ r}
  have compact : IsCompact T :=
    (s.convex _ (k.image c)).inter_right (isClosed_le d continuous_const)
  have m : T ⊆ range j := by rw [e]; exact fun _ h => lt_of_le_of_lt h.2 hr
  have q : IsCompact (j ⁻¹' T) :=
    a.emb.isEmbedding.isCompact_iff.mpr ((image_preimage_eq_of_subset m).symm ▸ compact)
  exact q.of_isClosed_subset (A.hull_closed L) (fun x hx =>
    ⟨hull_maps a.globals hx,u.hull a hx w⟩)

theorem HasSupports.supported (b : HasSupports f D)
    {j : Y → H n} (p : Presentation C j) (i : ∀ y, j y ∈ D) :
    Supported C (f ∘ j) := by
  intro y
  obtain ⟨L,h,e,u⟩ := b (j y) (i y)
  obtain ⟨a,k⟩ := p.pull ⊤ (Complex.exp ∘ L) (fun _ _ => (h _).cexp)
  have r (z : Y) : ‖C.val a z‖ = Real.exp (L (j z)).re := by
    rw [show C.val a z = Complex.exp (L (j z)) from k ⟨z,trivial⟩,Complex.norm_exp]
  exact ⟨a,(r y).trans (congrArg Real.exp e),fun z => (r z).trans_le
    (Real.exp_le_exp.mpr (u _ (i z)))⟩

/-- This statement allows closed analytic subspaces in the chart. -/
theorem HasSupports.slice (b : HasSupports f D)
    {j : V → H n} (p : Presentation (onOpen A V) j) (s : SteinOpen A V)
    (i : ∀ y, j y ∈ D) (d : ContinuousOn f D) (l : U ≤ V)
    (e : ∀ y : V, y.val ∈ U ↔ f (j y) < t) : SteinOpen A U := by
  have c := d.comp_continuous p.embedding.continuous i
  apply (b.supported p i).stein (chart_of_le A l) s c
  ext y
  exact (show y ∈ range (Set.inclusion l) ↔ y.val ∈ U from
    ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hy => ⟨⟨y.val,hy⟩,rfl⟩⟩).trans (e y)

end ANNS.ChapterIII.Bumping.Support
