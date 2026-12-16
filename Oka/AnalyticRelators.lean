module

public import Oka.AnalyticStalkPresentation

/-! Finite local relations present every stalk on the same neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


def Relators (s : I → Sec M U) (i : V ≤ U) (t : J → Row S I V) : Prop :=
  (∀ l, Equation M s i (t l)) ∧
    ∀ (W : Opens Y) (j : W ≤ V) (a : Row S I W), Equation M s (j.trans i) a →
      ∀ q ∈ W, ∃ (T : Opens Y) (k : T ≤ W), q ∈ T ∧
        ∃ d : Row S J T, ∀ u, (∑ l, d l * ρ S (k.trans j) (t l u)) = ρ S k (a u)

theorem relators (hM : Coherent S M) (s : I → Sec M U) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L)
      (t : L → Row S I V), Relators s i t :=
  solved M U hM s p hp

abbrev rows (t : J → Row S I V) (hp : p ∈ V) (l : J) : I → stalk S p :=
  StalkRing.germ S hp ∘ t l

theorem row_zero (ht : Relators s i t) (hp : p ∈ V) (l : J) :
    combine c s (i hp) (rows t hp l) = 0 := by
  rw [rows,combine_germs,show (∑ j, t l j • rst M i (s j)) = 0 from ht.1 l,at_zero]

theorem decompose (ht : Relators s i t) (hp : p ∈ V) (z : I → stalk S p)
    (hz : combine c s (i hp) z = 0) :
    ∃ w : J → stalk S p, ∀ k, (∑ l, w l * rows t hp l k) = z k := by
  obtain ⟨W,j,hw,r,hr,rfl⟩ := realize c s (i hp) z hz i hp
  obtain ⟨A,k,ha,d,hd⟩ := ht.2 W j r hr p hw
  refine ⟨StalkRing.germ S ha ∘ d,?_⟩
  intro u
  have e := congrArg (StalkRing.germ S ha) (hd u)
  simp only [map_sum,map_mul,StalkRing.restrict] at e
  exact e

theorem presentation (ht : Relators s i t) (hp : p ∈ V) :
    let _ := structureAt c M p
    LinearMap.ker (combine c s (i hp)) = Submodule.span (stalk S p) (Set.range (rows t hp)) := by
  let _ := structureAt c M p
  dsimp only
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro z hz
    obtain ⟨w,e⟩ := decompose c ht hp z hz
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨w,?_⟩
    funext k
    rw [Finset.sum_apply]
    exact e k
  · rintro _ ⟨l,rfl⟩
    exact row_zero c ht hp l

end Oka.Grauert.LocalRank
