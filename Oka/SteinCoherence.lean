module

public import Oka.SteinA

/-! Pulling generators of relations back from closed polyhedral embeddings. -/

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


namespace Piece

variable (P : Piece A) (H : IsStein A) {Y Z : Opens P.D}
variable {M : SheafOfModules.{0} A.R} [Fintype I]

theorem pull_res (i : Z ≤ Y) (b : Coeff P.baseRing Y) :
    P.pull H Z (ρ P.baseRing i b) = ρ A.R (P.dom_mono i) (P.pull H Y b) := by
  apply A.ext
  intro x
  rw [ev_pull,A.res,ev_pull]
  exact Cartan.Sec.eval_res _ _ _

theorem up_equation (s : I → Sec M U) (k : P.dom Y ≤ U)
    (j : Z ≤ Y) (a : I → Coeff P.baseRing Z) :
    Equation (P.pushed H M) (fun i => (P.upstairs H M Y).symm (rst M k (s i))) j a ↔
      Equation M s ((P.dom_mono j).trans k) (fun i => P.pull H Z (a i)) := by
  unfold Transfer.Equation
  rw [← (P.upstairs H M Z).injective.eq_iff, map_sum, map_zero]
  suffices e : (∑ x, P.upstairs H M Z (a x •
      rst (P.pushed H M) j ((P.upstairs H M Y).symm (rst M k (s x))))) =
      ∑ x, P.pull H Z (a x) • rst M ((P.dom_mono j).trans k) (s x) by rw [e]
  apply Finset.sum_congr rfl
  intro x _
  change P.pull H Z (a x) • rst M (P.dom_mono j) (rst M k (s x)) = _
  rw [rst_rst]

theorem solved_up (hc : Coherent P.baseRing (P.pushed H M))
    (s : I → Sec M U) (hp : p ∈ U) (hx : p ∈ P.outer) :
    Solved A.R U p I (fun i => Equation M s i) := by
  obtain ⟨Y,_,hy,k⟩ := P.shrink_point (P.dom_top hx) hp
  let z := P.map ⟨p,hx⟩
  have hz : z ∈ Y := mem_region.mp ((P.mem _).mp hy).2
  let t (i : I) := (P.upstairs H M Y).symm (rst M k (s i))
  obtain ⟨Z,j,hz',L,fL,g,hg,gen⟩ := solved _ Y hc t z hz
  refine ⟨P.dom Z,(P.dom_mono j).trans k,(P.mem _).mpr ⟨hx,mem_region.mpr hz'⟩,
    L,fL,fun l i => P.pull H Z (g l i),fun l => (P.up_equation H s k j _).mp (hg l),?_⟩
  intro W i a ha q hq
  obtain ⟨V,m,hv,n⟩ := P.shrink_point (i hq) hq
  let y := P.map ⟨q,P.dom_le V hv⟩
  have hyV : y ∈ V := mem_region.mp ((P.mem _).mp hv).2
  obtain ⟨T,r,ht,b,hb⟩ := P.lift_row H y hyV (fun u => ρ A.R n (a u))
  have he : Equation (P.pushed H M) t ((r.trans m).trans j) b := by
    apply (P.up_equation H s k _ _).mpr
    simp only [hb,Transfer.rr]
    exact ha.restrict M ((P.dom_mono r).trans n)
  obtain ⟨B,l,hB,c,hc'⟩ := gen T (r.trans m) b he y ht
  refine ⟨P.dom B,(P.dom_mono (l.trans r)).trans n,
    (P.mem _).mpr ⟨P.dom_le V hv,mem_region.mpr hB⟩,fun v => P.pull H B (c v),?_⟩
  intro u
  have e := congrArg (P.pull H B) (hc' u)
  rw [map_sum] at e
  simp only [map_mul,pull_res,hb,Transfer.rr] at e
  exact e

end Piece

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

omit [T2Space X] in
theorem IsStein.structure_coherent (H : IsStein A) :
    Coherent A.R (SheafOfModules.unit A.R) := by
  refine ⟨SiteSections.unit_isFiniteType _,?_⟩
  intro U n φ
  apply kernel_of_solved
  intro p hp
  obtain ⟨P,hp'⟩ := H.piece (isCompact_singleton (x := p))
  exact P.solved_up (M := SheafOfModules.unit A.R) H (P.algebra_coherent H) _ hp (P.inner_le (hp' (mem_singleton _)))

theorem IsStein.structure_vanish (H : IsStein A) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj (SheafOfModules.unit A.R)).H q) :=
  H.theoremB H.structure_coherent hq

end Oka.Stein
