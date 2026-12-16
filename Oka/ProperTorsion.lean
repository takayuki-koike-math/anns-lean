module

public import Oka.StalkTorsion

/-! Kernel and cokernel of multiplication on the actual higher direct image for a base parameter with finite zero locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
open Montel AtPoint
variable (sm : Smooth A) (a : Atlas A) (b : Atlas B) (bc : B.Calculus)
variable (hf : IsProperMap f) (hM : Coherent A.R M)
variable (s : B.Global) (hs : {y | B.val s y = 0}.Finite)


include sm a b bc hf hM hs in
theorem proper_annihilator_stalk (q : ℕ) (p : Y) :
    Small (Cuts.torsion (imageModule g q M) s) p := by
  obtain ⟨C⟩ := pairCover a hf p
  let _ : IsNoetherianRing (K B) := constants_noetherian bc (U := ⊤) ⟨p,trivial⟩
  let u := Cuts.multiply M (scalar g s)
  let e := Cech.iso g.ringMap (injectiveResolution M) q
  let t := Cuts.multiply (imageModule g q M) s
  let w := kernel.ι t ≫ e.hom
  exact torsion_finite g C b hM s (calculation g C b hM q)
    (calculation g C b (cokernel_coherent u hM.1 hM) (q-1))
    (calculation g C b (kernel_coherent u hM hM) q)
    (small_cuts g sm a bc hf hM s hs (q-1) p).1
    (small_cuts g sm a bc hf hM s hs q p).2 w
    (by unfold w; rw [Category.assoc,← Cuts.natural,← Category.assoc,kernel.condition,zero_comp])

include sm a b bc hf hM hs in
theorem proper_annihilator (q : ℕ) :
    Coherent B.R (Cuts.torsion (imageModule g q M) s) :=
  coherent_isolated b (proper_annihilator_stalk g sm a b bc hf hM s hs q)
    (isolated_finite hs (Cuts.away b s (fun _ h => h)).2)

include sm a b bc hf hM hs in
theorem proper_parameter (q k : ℕ) :
    Coherent B.R (Cuts.quotient (imageModule g q M) (s^k)) ∧
    Coherent B.R (Cuts.torsion (imageModule g q M) (s^k)) := by
  have ht : {y | B.val (s^k) y = 0}.Finite := by
    apply hs.subset
    intro y hy
    by_contra hn
    change B.ev (U := ⊤) ⟨y,trivial⟩ (s^k) = 0 at hy
    rw [map_pow] at hy
    exact (pow_ne_zero k (show B.val s y ≠ 0 from hn)) hy
  exact ⟨proper_reduction g sm a b bc hf hM _ ht q,
    proper_annihilator g sm a b bc hf hM _ ht q⟩

end Oka.Grauert
