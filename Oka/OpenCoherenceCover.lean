module

public import Oka.LocalGrauert

/-! Coherence can be checked on any open cover. Relations over a test open descend from its intersection with a member of the cover. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Stein Stein.Open


theorem solved_on_cover (hp : p ∈ V) (hu : p ∈ U) (h : Coherent (Open.ring V R) (Open.restrict V M))
    [Fintype I] (s : I → Sec M U) :
    Solved R U p I (fun j => Equation M s j) := by
  let k := Open.cut V U
  let t (a : I) := (Open.sec V M (Open.down V U)).symm (rst M k (s a))
  have eq {Z : Opens V} (l : Z ≤ Open.down V U) (a : I → Coeff (Open.ring V R) Z) :
      Equation (Open.restrict V M) t l a ↔ Equation M s ((Open.up_mono V l).trans k) a := by
    unfold Equation
    rw [← (Open.sec V M Z).injective.eq_iff,map_sum,map_zero]
    change (∑ u, a u • rst M (Open.up_mono V l) (rst M k (s u))) = 0 ↔ _
    simp only [rst_rst]
  obtain ⟨Z,j,hz,L,fL,g,hg,gen⟩ := solved _ (Open.down V U) h t ⟨p,hp⟩ hu
  let v := (Open.up_mono V j).trans k
  refine ⟨Open.up V Z,v,(Open.up_mem V ⟨p,hp⟩).mpr hz,L,fL,g,
    fun x => (eq j _).mp (hg x),?_⟩
  intro W l a ha x hx
  let w := Open.lift V l
  let a' := fun t => ρ R (Open.cut V W) (a t)
  have h' : Equation (Open.restrict V M) t (w.trans j) a' :=
    (eq _ _).mpr (Equation.restrict M ha (Open.cut V W))
  let y : V := ⟨x,Open.up_le V (l hx)⟩
  obtain ⟨T,m,ht,b,hb⟩ := gen (Open.down V W) w a' h' y hx
  refine ⟨Open.up V T,(Open.up_mono V m).trans (Open.cut V W),
    (Open.up_mem V y).mpr ht,b,fun u => ?_⟩
  exact (hb u).trans (Transfer.rr (Open.up_mono V m) (Open.cut V W) (a u))

theorem coherent_of_cover
    (h : ∀ p : Y,
      ∃ V : Opens Y, p ∈ V ∧ Coherent (ring V R) (restrict V M)) : Coherent R M := by
  constructor
  · apply Thickening.finite_of
    intro p
    obtain ⟨V,hp,h⟩ := h p
    let x : V := ⟨p,hp⟩
    obtain ⟨D,hd,I,fi,s,hs⟩ := SiteSections.getSections _ h.1 x
    refine ⟨up V D,(up_mem V x).mpr hd,I,fi,fun k => sec V M D (s k),?_⟩
    intro W i t q hq
    let y : V := ⟨q,up_le V (i hq)⟩
    let u := (sec V M (down V W)).symm (rst M (Open.cut V W) t)
    obtain ⟨T,k,j,ht,b,he⟩ := hs (down V W) (lift V i) u y hq
    refine ⟨up V T,(up_mono V k).trans (Open.cut V W),(up_mem V y).mpr ht,?_⟩
    rw [Thickening.spanAt]
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨b,?_⟩
    have hw := congrArg (sec V M T) he
    rw [map_sum] at hw
    exact hw.trans (rst_rst M (up_mono V k) (Open.cut V W) t)
  · intro D n φ
    apply kernel_of_solved
    intro p hp
    obtain ⟨V,hv,e⟩ := h p
    exact solved_on_cover hv hp e _

end Oka.Grauert.Locality
