module

public import ANNS.ChapterIII.PoleCurveDisc

/-! # ANNS V.4.6. Holomorphicity propagates along the connected center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter
open Set hiding center
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J 1)
variable {ρ t a : J → J → X → ℂ}
open AnalyticGeometry.Intersection.CurveChange Metric
variable {v : J → S → ℂ} {p q : S → ℂ}

def locus (v : J → S → ℂ) : Set S := {z | ∃ i, z ∈ P.U i ∧ B.atlas.Good (v i) z}

variable {P B}

theorem open_locus : IsOpen (locus B P v) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨i,hi,hv⟩
  filter_upwards [(P.U i).isOpen.eventually_mem hi,hv.near] with y hy h
  exact ⟨i,hy,h⟩

theorem transfer (hρ : P.Unitary ρ) (ha : P.Hol a)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v)
    (hi : z ∈ P.U i) (h : z ∈ locus B P v) : B.atlas.Good (v i) z := by
  obtain ⟨j,hj,hg⟩ := h
  have e := hρ.flat.good B.atlas i j hi hj
  apply (good_sub (good_mul e hg) (ha.center_good B i j z hi hj)).congr
  filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with y hy hz
  rw [← hv.2 i j y hy hz,sub_sub_cancel]

theorem closed_locus (hρ : P.Unitary ρ) (ha : P.Hol a)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v) :
    IsClosed (locus B P v) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show z ∈ iSup P.U by rw [P.cover]; trivial)
  have hn : ¬ B.atlas.Good (v i) z := fun h => hz ⟨i,hi,h⟩
  obtain ⟨p,q,hp,hq,he⟩ := P.split B i (hv.1 i)
  have hd := punctured_derivative hi (hp _ hi) (hq _ hi) he hn
  rw [eventually_nhdsWithin_iff] at hd
  filter_upwards [(P.U i).isOpen.eventually_mem hi,hd] with y hy h
  intro h'
  exact h (show y ≠ z by intro e; subst y; exact hz h')
    (derivative_zero hy (hp _ hy) (hq _ hy) he (transfer hρ ha hv hy h'))

/-- A non-holomorphic primitive is non-holomorphic as a germ in every
window. This is stronger than a statement about its derivative at a point. -/
theorem nowhere_good [PreconnectedSpace S] (hρ : P.Unitary ρ) (ha : P.Hol a)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center ρ) (center a) v)
    (hn : ∃ (i : J) (z : S), z ∈ P.U i ∧ ¬ B.atlas.Good (v i) z)
    (hi : z ∈ P.U i) : ¬ B.atlas.Good (v i) z := by
  intro h
  have e := IsClopen.eq_univ (show IsClopen (locus B P v) from
    ⟨closed_locus hρ ha hv,open_locus⟩) ⟨z,i,hi,h⟩
  obtain ⟨j,y,hj,hy⟩ := hn
  exact hy (transfer hρ ha hv hj (by rw [e]; trivial))

theorem isolated_exception [PreconnectedSpace S] (hm : 0 < m) (ht : P.Unitary t)
    (ho : P.Order t m) (hn : Obstructed P t m)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center (weight t m)) (center (edge P t m)) v)
    (hi : z ∈ P.U i) (hp : B.atlas.Good p z) (hq : B.atlas.AntiholomorphicAt q z)
    (he : Set.EqOn (v i) (p+q) (P.U i)) :
    ∀ᶠ y in 𝓝[≠] z, deriv (barPart P i q) (tangentChart P i y) ≠ 0 :=
  punctured_derivative hi hp hq he (nowhere_good (unitary ht m) (edge_good hm ho) hv
    (not_holomorphic hm ht ho hn hv) hi)

end ANNS.ChapterIII.UedaLevi
