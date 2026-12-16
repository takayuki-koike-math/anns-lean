module

public import Oka.CoefficientQuotient
public import Oka.FibreCoherence

/-! Direct images for arbitrary infinitesimal orders along common zero sets with finite image in the base. -/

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
open Cech Resolution Montel SiteSections
variable {M : SheafOfModules.{0} A.R} {Z : Set X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (g : Map A B f) (J : InjectiveResolution M) {q : ℕ}
variable {I : Type} [Fintype I]


namespace Cuts

/-- A finite generating list for the kth power of a finitely generated ideal.
Repeated factors and all mixed products are included. -/
def words (s : I → A.Global) (k : ℕ) : List A.Global :=
  (Finset.univ : Finset (Fin k → I)).toList.map fun j => (List.ofFn (s ∘ j)).prod

def jet (M : SheafOfModules.{0} A.R) (s : I → A.Global) (k : ℕ) :=
  modList M (words s k)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem jet_coherent (h : Coherent A.R M) (s : I → A.Global) (k : ℕ) :
    Coherent A.R (jet M s k) := coherent h _

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem jet_off (a : Atlas A) (s : I → A.Global) (k : ℕ) {U : Opens X}
    (h : ∀ x ∈ U, ∃ i, A.val (s i) x ≠ 0) : ZeroOn (jet M s k) U := by
  apply support a
  intro x hx
  obtain ⟨i,hi⟩ := h x hx
  let j (_ : Fin k) := i
  refine ⟨_,List.mem_map.mpr ⟨j,by simp,rfl⟩,?_⟩
  change A.ev (U := ⊤) ⟨x,trivial⟩ (List.ofFn (fun _ : Fin k => s i)).prod ≠ 0
  simp only [List.ofFn_const,List.prod_replicate,map_pow]
  exact pow_ne_zero _ hi

end Cuts

def pulled (s : I → B.Global) : I → A.Global := fun i => pull g.ringMap ⊤ (s i)

/-- For any coherent M and any positive order, quotient by all products
of that length. No assumption on the flatness of M or the map is needed. -/
theorem proper_jets (sm : Smooth A) (a : Atlas A) (b : Atlas B)
    (bc : B.Calculus) (hf : IsProperMap f) (hM : Coherent A.R M)
    (s : I → B.Global) (hs : {y | ∀ i, B.val (s i) y = 0}.Finite) (k q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj (Cuts.jet M (pulled g s) k)) := by
  apply proper_over_finite_set g sm a b bc hf (Cuts.jet_coherent hM _ _) hs _ q
  apply Cuts.jet_off a
  intro x hx
  change ¬∀ i, B.val (s i) (f x) = 0 at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact ⟨i,fun e => hi ((g.ev (s i) ⟨x,trivial⟩).symm.trans e)⟩

theorem proper_torsion (sm : Smooth A) (a : Atlas A) (b : Atlas B)
    (bc : B.Calculus) (hf : IsProperMap f) (hM : Coherent A.R M)
    (s : B.Global) (hs : {y | B.val s y = 0}.Finite) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj
      (Cuts.torsion M (pull g.ringMap ⊤ s))) := by
  let z : A.Global := pull g.ringMap ⊤ s
  apply proper_over_finite_set g sm a b bc hf (kernel_coherent (Cuts.multiply M z) hM hM) hs _ q
  intro W i t
  have he (x : W) : A.val z x ≠ 0 :=
    fun e => (i x.property) ((g.ev s ⟨x.val,trivial⟩).symm.trans e)
  choose D hd d ed using fun x : W => a.inverse x z (he x)
  apply local_eq _ (A := fun x => W ⊓ D x) (fun _ => inf_le_left)
    (fun x hx => ⟨⟨x,hx⟩,hx,hd ⟨x,hx⟩⟩)
  intro x
  rw [rst_zero]
  exact Cuts.torsion_off z (U := D x) (F := M) (.inr ⟨d x,ed x⟩) inf_le_right _

end Oka.Grauert
