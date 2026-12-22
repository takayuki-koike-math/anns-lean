module

public import ANNS.ChapterIII.PoleContinuation

/-! # ANNS V.4.6. The finite set at which all adapted derivatives may vanish -/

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

/-- A finite exceptional set is enough. One may use a different adapted
window at each point outside the set. At its points, one can return to
the original choice. -/
structure DerivativeCover (v : J → S → ℂ) where
  hol : J → S → ℂ
  anti : J → S → ℂ
  first : ∀ i z, z ∈ P.U i → B.atlas.Good (hol i) z
  second : ∀ i z, z ∈ P.U i → B.atlas.AntiholomorphicAt (anti i) z
  eq : ∀ i, Set.EqOn (v i) (hol i + anti i) (P.U i)
  exceptions : Finset S
  index : S → J
  mem : ∀ z : S, z ∈ P.U (index z)
  nonzero : ∀ z : S, z ∉ exceptions →
    deriv (barPart P (index z) (anti (index z))) (tangentChart P (index z) z) ≠ 0

variable {P B}

theorem derivative_cover [CompactSpace S] [PreconnectedSpace S]
    (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m) (hn : Obstructed P t m)
    (hv : FlatPrimitive.Primitive B.atlas P.U (center (weight t m)) (center (edge P t m)) v) :
    Nonempty (DerivativeCover B P v) := by
  choose p q hp hq he using fun i => P.split B i (hv.1 i)
  have home (z : S) : ∃ i, z ∈ P.U i := Opens.mem_iSup.mp (by rw [P.cover]; trivial)
  choose I hI using home
  have hz (z : S) : ∀ᶠ y in 𝓝 z, y ∈ P.U (I z) ∧ (y ≠ z →
      deriv (barPart P (I z) (q (I z))) (tangentChart P (I z) y) ≠ 0) := by
    have e := isolated_exception hm ht ho hn hv (hI z) (hp _ _ (hI z)) (hq _ _ (hI z)) (he _)
    rw [eventually_nhdsWithin_iff] at e
    exact ((P.U (I z)).isOpen.eventually_mem (hI z)).and e
  choose T hT hoT hx using fun z => mem_nhds_iff.mp (hz z)
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover T hoT
    (fun z _ => mem_iUnion.mpr ⟨z,hx z⟩)
  choose c hc hy using fun z => mem_iUnion₂.mp (hL (mem_univ z))
  refine ⟨p,q,hp,hq,he,L,fun z => I (c z),fun z => (hT _ (hy z)).1,?_⟩
  intro z h
  exact (hT _ (hy z)).2 (fun e => h (e.symm ▸ hc z))

end ANNS.ChapterIII.UedaLevi
