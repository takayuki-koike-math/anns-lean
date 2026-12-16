module

public import Oka.SteinIntersections
public import Oka.SteinCoherence

/-! Locality of relations and Oka coherence on a reduced space with a Stein basis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Stein


theorem solved_from_open (i : V ≤ U) (hp : p ∈ V) (h : Coherent (Open.ring V R) (Open.restrict V M))
    [Fintype I] (s : I → Sec M U) :
    Solved R U p I (fun j => Equation M s j) := by
  let k := (Open.up_le V (Y := ⊤)).trans i
  let t (a : I) := (Open.sec V M ⊤).symm (rst M k (s a))
  have eq {Z : Opens V} (l : Z ≤ ⊤) (a : I → Coeff (Open.ring V R) Z) :
      Equation (Open.restrict V M) t l a ↔ Equation M s ((Open.up_mono V l).trans k) a := by
    unfold Equation
    rw [← (Open.sec V M Z).injective.eq_iff,map_sum,map_zero]
    change (∑ u, a u • rst M (Open.up_mono V l) (rst M k (s u))) = 0 ↔ _
    simp only [rst_rst]
  obtain ⟨Z,j,hz,L,fL,g,hg,gen⟩ := solved _ ⊤ h t ⟨p,hp⟩ trivial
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

theorem Atlas.coherent [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {A : Functions Y} (a : Atlas A) : Coherent A.R (SheafOfModules.unit A.R) := by
  refine ⟨SiteSections.unit_isFiniteType _,?_⟩
  intro U n φ
  apply kernel_of_solved
  intro p hp
  obtain ⟨V,i,hv,h⟩ := a p U hp
  let _ : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  exact solved_from_open (M := SheafOfModules.unit A.R) i hv (IsStein.structure_coherent h) _

end Oka.Grauert
