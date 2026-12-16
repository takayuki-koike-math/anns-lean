module

public import Oka.PieceCoherence

/-! Transfer of local generating systems to and from an embedded polyhedron. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}


variable {M : SheafOfModules.{0} A.R} [Fintype J]

def Spans (M : SheafOfModules.{0} A.R) (g : J → Sec M U) :=
  ∀ {W : Opens X} (i : W ≤ U) (s : Sec M W) (x : X), x ∈ W →
    ∃ T : Opens X, ∃ j : T ≤ W, x ∈ T ∧ ∃ b : J → Coeff A.R T,
      (∑ k, b k • rst M (j.trans i) (g k)) = rst M j s

theorem Spans.restrict {g : J → Sec M U} (hg : Spans M g) (i : W ≤ U) :
    Spans M (fun k => rst M i (g k)) := by
  intro T t s x hx
  obtain ⟨B,j,hb,c,hc⟩ := hg (t.trans i) s x hx
  exact ⟨B,j,hb,c,by simpa only [rst_rst] using hc⟩

namespace Piece
variable (P : Piece A) {Y Z : Opens P.D}
open Cartan.Sec

theorem shrink {C : Set P.V} (hc : C ⊆ region Y)
    (h : ∀ x ∈ P.outer, P.f x ∈ C → x ∈ U) :
    ∃ Z : Opens P.D, C ⊆ region Z ∧ Z ≤ Y ∧ P.dom Z ≤ U := by
  obtain ⟨Z,hz,i,he⟩ := neighborhood (C := {w | ∀ x ∈ P.outer, P.f x = w → x ∈ U})
    hc (fun z hz => P.near (region_sub Y (hc hz))
      (fun x hx ex => U.isOpen.mem_nhds (h x hx (by rwa [ex]))))
  refine ⟨Z,hz,i,fun x hx => ?_⟩
  exact he ((P.mem Z).mp hx).2 x (P.dom_le _ hx) rfl

theorem shrink_point {x : X} (hx : x ∈ P.dom Y) (hu : x ∈ U) :
    ∃ Z : Opens P.D, Z ≤ Y ∧ x ∈ P.dom Z ∧ P.dom Z ≤ U := by
  have hp := (P.mem _).mp hx
  obtain ⟨Z,hz,i,he⟩ := P.shrink (singleton_subset_iff.mpr hp.2)
    (fun y hy ey => (P.inj hy hp.1 (mem_singleton_iff.mp ey)).symm ▸ hu)
  exact ⟨Z,i,(P.mem _).mpr ⟨hp.1,hz (mem_singleton _)⟩,he⟩

theorem inner_sub (hy : P.K ⊆ region Y) : P.inner ≤ P.dom Y :=
  fun _ hx => (P.mem _).mpr ⟨P.inner_le hx,hy (P.small hx.2)⟩

variable (H : IsStein A)

theorem up_combine (g : J → Vec (P.pushed H M) Unit Y) (i : Z ≤ Y) (b : Row J Z) :
    P.upstairs H M Z (combine (cutRows i g) b ()) =
      ∑ k, P.pull H Z (b k) • rst M (P.dom_mono i) (P.upstairs H M Y (g k ())) := by
  rw [combine_apply,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

theorem spans_up (g : J → Vec (P.pushed H M) Unit Y)
    (hg : Cartan.Sec.Spans (all _) le_top g) :
    Spans M (fun k => P.upstairs H M Y (g k ())) := by
  intro W i s x hx
  obtain ⟨Z,k,hz,j⟩ := P.shrink_point (i hx) hx
  let t : Vec (P.pushed H M) Unit Z := fun _ => (P.upstairs H M Z).symm (rst M j s)
  let y := P.atY (Y := Z) ⟨x,hz⟩
  obtain ⟨Q,l,hQ,b,hb⟩ := hg.2 k t trivial y.val y.property
  have hxx : x ∈ P.dom Q := (P.mem _).mpr ⟨P.dom_le _ hz,
    mem_region.mpr (show y.val ∈ Q from hQ)⟩
  refine ⟨_,(P.dom_mono l).trans j,hxx,fun u => P.pull H Q (b u),?_⟩
  have eq := congrArg (P.upstairs H M Q) (congrFun hb ())
  rw [up_combine] at eq
  exact eq.trans (rst_rst M (P.dom_mono l) j s)

include H in
theorem generators [T2Space X] (h : Coherent A.R M) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Transfer.Sec M P.inner), Spans M g := by
  have hm := P.coherent H h
  obtain ⟨Y,i,hy,I,fi,g,hg⟩ := (on_brick P.D P.brick).1 hm
    (by rw [region_top]; exact P.room') (all _) (Cartan.Sec.all_finite hm.1)
  exact ⟨I,fi,_,Spans.restrict (P.spans_up H g hg) (P.inner_sub hy)⟩

end Oka.Stein.Piece
