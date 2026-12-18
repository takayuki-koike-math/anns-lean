module

public import Oka.CurveCoordinate
public import Oka.BoundedTorsionRows

/-! Finite local generators and independence, expressed directly on sections and on germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable [Fintype I] {s : I → Sec N U}


def Spans (s : I → Sec N U) (p : Y) : Prop :=
  ∀ {V : Opens Y} (i : V ≤ U), p ∈ V → ∀ x : Sec N V,
    ∃ (W : Opens Y) (j : W ≤ V), p ∈ W ∧ ∃ a : Row B.R I W,
      PowerBound.combine s (j.trans i) a = rst N j x

def Minimal (s : I → Sec N U) (p : Y) : Prop :=
  ∀ {V : Opens Y} (i : V ≤ U) (hp : p ∈ V) (a : Row B.R I V),
    Equation N s i a → ∀ r, B.ev ⟨p,hp⟩ (a r) = 0

def Independent (s : I → Sec N U) (p : Y) : Prop :=
  ∀ {V : Opens Y} (i : V ≤ U), p ∈ V → ∀ a : Row B.R I V, Equation N s i a →
    ∃ (W : Opens Y) (j : W ≤ V), p ∈ W ∧ cut j a = 0

def Frame (s : I → Sec N U) : Prop :=
  Generates N s ∧ ∀ {V : Opens Y} (i : V ≤ U) (a : Row B.R I V),
    Equation N s i a → a = 0

def FreeNear (N : SheafOfModules.{0} B.R) (p : Y) (r : ℕ) : Prop :=
  ∃ (U : Opens Y), p ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (s : I → Sec N U),
    Fintype.card I = r ∧ Frame s

abbrev shrink (s : I → Sec N U) (i : V ≤ U) := fun l => rst N i (s l)

theorem spans_of_generates (hs : Generates N s) (p : Y) : Spans s p :=
  fun i hp x => hs.expand i x p hp

theorem generates_of_spans (hs : ∀ p ∈ U, Spans s p) : Generates N s := by
  intro W i x p hp
  obtain ⟨V,j,hv,a,he⟩ := hs p (i hp) i hp x
  exact ⟨V,j,hv,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,he⟩⟩

theorem Spans.shrink (hs : Spans s p) (i : V ≤ U) : Spans (shrink s i) p := by
  intro W j hp x
  obtain ⟨Z,k,hz,a,he⟩ := hs (j.trans i) hp x
  exact ⟨Z,k,hz,a,by simpa only [PowerBound.combine,Curve.shrink,rst_rst] using he⟩

theorem equation_shrink (i : V ≤ U) (j : W ≤ V) (a : Row B.R I W) :
    Equation N (shrink s i) j a ↔ Equation N s (j.trans i) a := by
  simp only [Equation,shrink,rst_rst]

theorem Minimal.shrink (h : Minimal s p) (i : V ≤ U) : Minimal (shrink s i) p :=
  fun j hp a e => h (j.trans i) hp a ((equation_shrink i j a).mp e)

theorem Independent.minimal (h : Independent s p) : Minimal s p := by
  intro V i hp a ha r
  obtain ⟨W,j,hw,he⟩ := h i hp a ha
  have e : ρ B.R j (a r) = 0 := congrFun he r
  rw [← B.res j ⟨p,hw⟩,e,map_zero]

theorem Frame.independent (h : Frame s) (p : Y) : Independent s p := by
  intro V i hp a ha
  exact ⟨V,le_rfl,hp,(cut_id _).trans (h.2 i a ha)⟩

theorem coeff_zero {V : Opens Y} {a : Coeff B.R V}
    (h : ∀ (x : Y), x ∈ V → ∃ (W : Opens Y) (i : W ≤ V), x ∈ W ∧ ρ B.R i a = 0) :
    a = 0 := by
  apply B.ext
  rintro ⟨x,hx⟩
  obtain ⟨W,i,hw,hW⟩ := h x hx
  rw [← B.res i ⟨x,hw⟩,hW,map_zero,map_zero]

theorem frame_of (h : ∀ p ∈ U, Spans s p ∧ Independent s p) : Frame s := by
  refine ⟨generates_of_spans (fun p hp => (h p hp).1),?_⟩
  intro V i a ha
  funext j
  apply coeff_zero
  intro p hp
  obtain ⟨W,k,hw,hk⟩ := (h p (i hp)).2 i hp a ha
  exact ⟨W,k,hw,congrFun hk j⟩

end Oka.Grauert.Curve
