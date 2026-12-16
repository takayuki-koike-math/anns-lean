module

public import Oka.CutTests
public import Oka.CutStart
public import Oka.GeneralGrauert

/-! Reduction of Grauert's theorem to compactness and one-variable graph division for the terms of the Čech complex, without assumptions about any of the augmented cycle spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {C D : Tower A.R} {r : Restriction C D}
variable {O : Opens Y} {basis : Tests O} {m n : ℕ}
variable {P : Columns (C.X (n+1)) U J} {i : V ≤ U} {k : W ≤ V}
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]


/-- Both conditions concern unaugmented cochain spaces. In the compactness
condition the base and the covering sets are shrunk simultaneously. -/
structure Data (sm : Montel.Smooth A) (r : Restriction C D) (O : Opens Y) where
  H : Scalars sm
  F : Fields sm C
  G : Fields sm D
  bounded : Relative F G r
  cuts : Divides H F O
  compact : ∀ {V W : Opens Y} (k : W ≤ V), Good A O V → Good A O W →
    ∀ K : Compacts V, Inside k K → Joint H F G r k

theorem estimates (a : Atlas A) (c : LocalCuts A) (p : Y) (E : Data sm r O)
    (cmp : Comparison r (tests a c O))
    (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0) :
    Estimates r (tests a c O) p m := by
  intro n U J P tail hp
  obtain ⟨fJ⟩ := tailFinite tail
  let basis := tests a c O
  obtain ⟨B,b,hp',hb⟩ := basis.small tail.le p hp
  obtain ⟨V,j,K,hv,bv,hk⟩ := nested basis (b.trans tail.le) hp'
  obtain ⟨T,l,L,ht,bt,hl⟩ := nested basis (j.trans (b.trans tail.le)) hv
  refine ⟨T,l.trans (j.trans b),ht,bt,uniform_approx E.bounded cmp top tail b
    (E.compact j hb bv K hk) bv (Divides.nested E.cuts hb bv j) hl ?_⟩
  intro W k hw
  exact Divides.nested E.cuts hb hw _

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable {M : SheafOfModules.{0} A.R}
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {sm : Montel.Smooth B}

def Input (sm : Montel.Smooth B) (C : PairCover A f p) (g : Map A B f)
    (M : SheafOfModules.{0} A.R) :=
  Nonempty (Data sm (first (C.reduction g M)) C.base)

theorem presentation (C : PairCover A f p) (g : Map A B f)
    (b : Atlas B) (c : LocalCuts B) (hM : Coherent A.R M) (q : ℕ) (e : Input sm C g M) :
    ∃ U : Opens Y, p ∈ U ∧
      Nonempty (Window (Cech.H g.ringMap (injectiveResolution M) q) U) := by
  obtain ⟨E⟩ := e
  let basis := tests b c C.base
  have hb : ∀ V, basis.good V → SteinOpen B V := fun _ h => h.1
  have cmp := comparison (C.compare g hM hb)
  have he : Estimates (first (C.reduction g M)) basis p C.s.toList.length :=
    estimates b c p E cmp (top g.ringMap M C.large C.s.toList)
  by_cases hn : q+1 ≤ C.s.card
  · exact window he cmp C.mem (by simpa using hn : q+1 ≤ C.s.toList.length)
      (model (C.model g hM hb _ q))
  · by_cases hq : 0 < q
    · have hz : ZeroOn (((direct g.ringMap).rightDerived q).obj M) C.base := C.zeroOn g b hM hq (by omega)
      exact ⟨C.base,C.mem,⟨emptyWindow (ZeroOn.iso
        (Cech.iso g.ringMap (injectiveResolution M) q).symm hz)⟩⟩
    · have e : C.s = ∅ := Finset.card_eq_zero.mp (by omega)
      have empty : pre f C.base ≤ (⊥ : Opens X) := by simpa [e] using C.covers
      have hz : ZeroOn (Cech.H g.ringMap (injectiveResolution M) q) C.base := by
        apply (classModel (derivedComplex g.ringMap M) q C.base).zero
        intro V i x _ y hy
        exact ⟨V,le_rfl,hy,0,empty_eq (Resolution.term (injectiveResolution M) q)
          (D := pre f V) (fun _ h => empty (pre_le f i h)) _ _⟩
      exact ⟨C.base,C.mem,⟨emptyWindow hz⟩⟩

theorem of_graph (g : Map A B f) (b : Atlas B) (c : LocalCuts B)
    (hM : Coherent A.R M) (e : ∀ p, ∃ C : PairCover A f p, Input sm C g M)
    (q : ℕ) : Coherent B.R (imageModule g q M) := by
  apply Transfer.coherent_via_iso (Cech.iso g.ringMap (injectiveResolution M) q)
  apply coherent_of_windows b.coherent
  intro p
  obtain ⟨C,hC⟩ := e p
  exact presentation C g b c hM q hC

end Oka.Grauert.Cut
