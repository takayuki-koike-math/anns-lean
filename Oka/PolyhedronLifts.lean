module

public import Oka.PolyhedronSpans

/-! Local and compact coefficient lifting in a variable ambient polydisc. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}
variable {M : SheafOfModules.{0} A.R} [Fintype J]


open Cartan.Sec
variable (H : IsStein A)

theorem lift_row (q : P.D) (hq : q ∈ Y) (a : J → Coeff A.R (P.dom Y)) :
    ∃ T : Opens P.D, ∃ k : T ≤ Y, q ∈ T ∧ ∃ b : Row J T,
      ∀ j, P.pull H T (b j) = ρ A.R (P.dom_mono k) (a j) := by
  choose g hg he using fun j => P.lift_scalar (a j) (mem_region.mpr hq)
  obtain ⟨N,hn,ho,hqN⟩ := mem_nhds_iff.mp (eventually_all.mpr
    (fun j => (hg j).eventually_analyticAt.and (he j)))
  let V : Opens P.D := Y ⊓ ⟨Subtype.val ⁻¹' N, ho.preimage continuous_subtypeVal⟩
  let b (j : J) : RingOn V := ofHol (g j) (by
    rintro _ ⟨r,hr,rfl⟩
    exact (hn hr.2 j).1)
  refine ⟨V,inf_le_left,⟨hq,hqN⟩,b,?_⟩
  intro j
  apply A.ext
  intro x
  rw [ev_pull,A.res]
  exact ((hn (P.atY x).property.2 j).2 _ rfl).symm

theorem local_combination (g : J → Transfer.Sec M (P.dom Y)) (hg : Spans M g)
    (i : Z ≤ Y) (s : Transfer.Sec M (P.dom Z)) (q : P.D) (hq : q ∈ Z) :
    ∃ V : Opens P.D, ∃ k : V ≤ Z, q ∈ V ∧ ∃ b : Row J V,
      (∑ j, P.pull H V (b j) • rst M (P.dom_mono (k.trans i)) (g j)) =
        rst M (P.dom_mono k) s := by
  by_cases h : ∃ x ∈ P.outer, P.f x = q.val
  · obtain ⟨x,hx,he⟩ := h
    have hw : x ∈ P.dom Z := (P.mem _).mpr ⟨hx,by rw [he]; exact mem_region.mpr hq⟩
    obtain ⟨W,j,hW,a,ha⟩ := hg (P.dom_mono i) s x hw
    obtain ⟨T,k,ht,l⟩ := P.shrink_point hw hW
    have hqT : q ∈ T := mem_region.mp (by rw [← he]; exact ((P.mem _).mp ht).2)
    obtain ⟨V,r,hv,b,hb⟩ := P.lift_row H q hqT (fun u => ρ A.R l (a u))
    have hh := congrArg (rst M ((P.dom_mono r).trans l)) ha
    rw [rst_sum,rst_rst] at hh
    refine ⟨V,r.trans k,hv,b,Eq.trans ?_ hh⟩
    apply Finset.sum_congr rfl
    intro u _
    rw [hb,Transfer.rr,rst_smul,rst_rst]
  · obtain ⟨V,hv,j,k⟩ := P.shrink (U := ⊥)
      (singleton_subset_iff.mpr (mem_region.mpr hq))
      (fun x hx ex => (h ⟨x,hx,mem_singleton_iff.mp ex⟩).elim)
    exact ⟨V,j,mem_region.mp (hv (mem_singleton _)),0,
      empty_eq M (fun _ hx => k hx) _ _⟩

theorem spans_down (g : J → Transfer.Sec M (P.dom Y)) (hg : Spans M g) :
    Cartan.Sec.Spans (all (P.pushed H M)) le_top (U := Y)
      (fun j _ => (P.upstairs H M Y).symm (g j)) := by
  refine ⟨fun _ => trivial,?_⟩
  intro Z i s _ q hq
  obtain ⟨V,k,hv,b,hb⟩ := P.local_combination H g hg i (P.upstairs H M Z (s ())) q hq
  refine ⟨V,k,hv,b,?_⟩
  funext u
  cases u
  apply (P.upstairs H M V).injective
  rw [up_combine]
  exact hb

include H in
theorem represent [T2Space X] (h : Coherent A.R M) (i : P.outer ≤ U)
    {g : J → Transfer.Sec M U} (hg : Spans M g) (s : Transfer.Sec M U) :
    ∃ (a : J → Coeff A.R P.inner) (b : J → P.V → ℂ), (∀ j, AnalyticOnNhd ℂ (b j) P.K) ∧
      (∀ j (x : P.inner), A.ev x (a j) = b j (P.f x)) ∧
      (∑ j, a j • rst M (P.inner_le.trans i) (g j)) = rst M (P.inner_le.trans i) s := by
  let k := (P.dom_le ⊤).trans i
  let d : Vec (P.pushed H M) Unit ⊤ := fun _ => (P.upstairs H M ⊤).symm (rst M k s)
  have hspan := P.spans_down H (Y := ⊤) (fun j => rst M k (g j)) (Spans.restrict hg k)
  obtain ⟨Y,hy,r,a,ha⟩ := Lifts.represent (on_brick P.D P.brick).2
    (P.coherent H h) (by rw [region_top]; exact P.room') hspan (s := d) trivial
  let l := P.inner_sub hy
  refine ⟨fun j => ρ A.R l (P.pull H Y (a j)),fun j => fn (a j),
    fun j => (analytic_fn _).mono hy,?_,?_⟩
  · intro j x
    rw [A.res,P.ev_pull]
    exact (functionOfSection_value _ _ _ (P.atY ⟨x,l x.property⟩)).symm
  · have he := congrArg (P.upstairs H M Y) (congrFun ha ())
    rw [up_combine] at he
    change (∑ j, P.pull H Y (a j) • rst M (P.dom_mono r) (rst M k (g j))) =
      rst M (P.dom_mono r) (rst M k s) at he
    have hd := congrArg (rst M l) he
    simpa only [rst_sum,rst_smul,rst_rst] using hd

end Oka.Stein.Piece
