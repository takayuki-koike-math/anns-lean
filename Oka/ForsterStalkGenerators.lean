module

public import Oka.ForsterPerturbation

/-! Pointwise generation and correction of a tuple given generators modulo its first section. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

def SpansAt (s : I → Sec M ⊤) (x : X) : Prop :=
  generates X.scalars M x (germs X.scalars s trivial)

theorem spans_iff (s : I → Sec M ⊤) :
    Thickening.Generates M s ↔ ∀ x : X, SpansAt s x :=
  ⟨fun g _ => germs_generate X.scalars g trivial,
    fun h => generates_of_germs X.scalars fun x _ => h x⟩

theorem spans_of_zero (m : Coherent X.R M) (s : I → Sec M ⊤) (h : number M x = 0) :
    SpansAt s x := by
  let _ := fibre_finite m x
  have : Subsingleton (fibre M x) := Module.finrank_zero_iff.mp h
  apply generate_of_columns X.T X.scalars M x X.atlas _ m.1
  exact fun _ => ⟨0,Subsingleton.elim _ _⟩

theorem spans_iff_fibre (m : Coherent X.R M) (s : I → Sec M ⊤) (x : X) :
    SpansAt s x ↔ Submodule.span ℂ (Set.range fun i => fibreValue (s i) x) = ⊤ := by
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top]
  exact generates_iff X.T X.scalars M x X.atlas (constants X) _ m.1

theorem SpansAt.congr (m : Coherent X.R M) {s t : I → Sec M ⊤} (h : SpansAt s x)
    (e : ∀ i, fibreValue (s i) x = fibreValue (t i) x) : SpansAt t x := by
  rw [spans_iff_fibre m,← funext e]
  exact (spans_iff_fibre m s x).mp h

theorem spans_of_tail (s : Fin (k+1) → Sec M ⊤)
    (v : Fin k → Sec (quotient (fun _ : Unit => s 0)) ⊤)
    (g : SpansAt v x)
    (e : ∀ j, action (quotientMap (fun _ : Unit => s 0)) ⊤ (s j.succ) = v j) :
    SpansAt s x := by
  let a := fun _ : Unit => s 0
  let u := linearStalk (quotientMap a) x
  let _ := StalkModule.structureAt X.scalars M x
  let _ := StalkModule.structureAt X.scalars (quotient a) x
  have hx : x ∈ (⊤ : Opens X) := trivial
  let P := Uniformity.familyAt X.scalars s hx
  have l : P.map u = ⊤ := by
    apply top_unique
    change Submodule.span _ (Set.range (germs X.scalars v hx)) = ⊤ at g
    rw [← g]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.mem_map.mpr ⟨_,Uniformity.family_mem X.scalars s hx i.succ,?_⟩
    change morph X.scalars x (quotientMap a) (ComplexStalk.germ X.scalars M hx (s i.succ)) =
      ComplexStalk.germ X.scalars _ hx (v i)
    rw [morph_germ,e]
  have b : Uniformity.familyAt X.scalars a hx ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact Uniformity.family_mem X.scalars s hx 0
  change P = ⊤
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp (show u z ∈ P.map u by rw [l]; trivial)
  have j : u (z-w) = 0 := by rw [map_sub,he,sub_self]
  exact (sub_add_cancel z w) ▸ P.add_mem (b ((quotient_ker a x _).mp j)) hw
end Oka.Grauert.Forster
