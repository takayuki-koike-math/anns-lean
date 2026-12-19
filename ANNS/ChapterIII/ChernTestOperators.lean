module

public import ANNS.ChapterIII.ChernLeibniz
public import ANNS.ChapterIII.DistributionalDolbeault

/-! # ANNS III.2.107. The two Chern operators and their formal adjoints on compactly supported tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

structure ChernPart (g : Fundamental.Metric b) (h : P.Metric) (p q k l : ℕ) where
  side : Side
  D : Tests P p q →ₗ[ℂ] Tests P k l
  B : Tests P k l →ₗ[ℂ] Tests P p q
  ibp : ∀ u v, ⟪embed g h k l (D u),embed g h k l v⟫_ℂ = ⟪embed g h p q u,embed g h p q (B v)⟫_ℂ
  d_support : ∀ {K : Set X}, IsClosed K → ∀ u, Supported u.val K → Supported (D u).val K
  b_support : ∀ {K : Set X}, IsClosed K → ∀ v, Supported v.val K → Supported (B v).val K
  calcD : ∀ {f : X → ℂ} (hf : P.SmoothOn ⊤ f) (u : Tests P p q) (a : P.Inside ⊤)
    (z : a.val.domain), values (D (scalarTest hf p q u)).val a z =
      f (a.val.e.symm z) • values (D u).val a z +
        principal side (f ∘ a.val.e.symm) z (values u.val a z)

namespace ChernPart

variable {g h} {l : ℕ}

def toPair (T : ChernPart g h p q k l) :
    GraphCore.Pair (Tests P p q) (Tests P k l) (L2Forms g h p q) (L2Forms g h k l) :=
  ⟨embed g h p q,embed g h k l,T.D,T.B,T.ibp⟩

variable (g h)

def antiholomorphic (p q : ℕ) : ChernPart g h p q p (q+1) where
  side := .anti
  D := testD P p q
  B := testB g h p q
  ibp := (dolbeaultPair g h p q).ibp
  d_support hk _ hs := hs.anti hk
  b_support hk _ hs := Supported.antiDag g h hs hk
  calcD hf u := rule_anti hf u.val

theorem antiholomorphic_pair (p q : ℕ) :
    (antiholomorphic g h p q).toPair = dolbeaultPair g h p q := rfl

def testH (p q : ℕ) : Tests P p q →ₗ[ℂ] Tests P (p+1) q :=
  ((hol h ⊤).comp (tests P p q).subtype).codRestrict _ fun u ↦ by
    obtain ⟨K,hk,hu⟩ := test_compact u
    exact ⟨hol_type h (test_degree u),K,hk,Supported.hol h hu hk.isClosed⟩

def testHB (P : Presentation A V r) (p q : ℕ) : Tests P (p+1) q →ₗ[ℂ] Tests P p q :=
  ((holDag g P ⊤).comp (tests P (p+1) q).subtype).codRestrict _ fun u ↦ by
    obtain ⟨K,hk,hu⟩ := test_compact u
    exact ⟨holDag_type g (test_degree u),K,hk,Supported.holDag g hu hk.isClosed⟩

def holomorphic (p q : ℕ) : ChernPart g h p q (p+1) q where
  side := .hol
  D := testH h p q
  B := testHB g P p q
  ibp u v := by
    rw [embed_inner,embed_inner]
    exact (hol_formal g h v.val u.val (Or.inl (test_compact v))).symm
  d_support hk _ hs := Supported.hol h hs hk
  b_support hk _ hs := Supported.holDag g hs hk
  calcD hf u := rule_hol h hf u.val

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
