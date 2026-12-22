module

public import ANNS.ChapterIII.KazamaStein
public import ANNS.ChapterIII.BumpCokernel

/-! # ANNS III.2.199. Acyclic pairs, their obstruction map, and II.3.61 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set Function
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open Oka.Grauert.AnalyticSpace Oka.Grauert.Serre
open ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.Coherence
open scoped ANNS.ChapterIII.SectionTopology
open Oka.Transfer CategoryTheory.Abelian
attribute [local instance] has_ext
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {P Q : Opens X} {n : ℕ}

theorem onto_obstruction {Y : TopCat.{0}} {F : AbSheaf Y} {P Q : Opens Y}
    (i : Subsingleton (Sheaf.H'.{0} F 1 P)) (j : Subsingleton (Sheaf.H'.{0} F 1 Q)) :
    Surjective (obstruction F P Q) := by
  let S := Opens.mayerVietorisSquare P Q
  have h : (ShortComplex.mk (S.δ F 0 1 rfl) (S.toBiprod F 1)
      (S.δ_toBiprod F 0 1 rfl)).Exact := (S.sequence_exact F 0 1 rfl).exact 2
  intro x
  have t : S.toBiprod F 1 x = 0 := by
    rw [S.toBiprod_apply]
    change (AddCommGrpCat.biprodIsoProd (Sheaf.H'.{0} F 1 P)
      (Sheaf.H'.{0} F 1 Q)).inv (restrictCoh F le_sup_left _ x,restrictCoh F le_sup_right _ x) = 0
    rw [i.elim (restrictCoh F (le_sup_left : P ≤ P ⊔ Q) 1 x) 0,
      j.elim (restrictCoh F (le_sup_right : Q ≤ P ⊔ Q) 1 x) 0]
    exact map_zero _
  obtain ⟨z,d⟩ := (ShortComplex.ab_exact_iff _).mp h x t
  refine ⟨zeroth F (P ⊓ Q) z,?_⟩
  change S.δ F 0 1 rfl ((zeroth F (P ⊓ Q)).symm _) = _
  rw [AddEquiv.symm_apply_apply]
  exact d

theorem onto_linear (m : Oka.AnalyticSheaf.Coherent X.R M)
    (i : SteinOpen X.A P) (j : SteinOpen X.A Q) :
    let _ := atOpenScalars (X:=X) M (P ⊔ Q) 1
    Surjective (obstructionLinear (X:=X) M P Q) := by
  let _ := atOpenScalars (X:=X) M (P ⊔ Q) 1
  exact (toDerived (X:=X) M (P ⊔ Q) 1).surjective.comp
    (onto_obstruction (acyclic m i 1 zero_lt_one) (acyclic m j 1 zero_lt_one))

theorem higher_pair (m : Oka.AnalyticSheaf.Coherent X.R M)
    (i : SteinOpen X.A P) (j : SteinOpen X.A Q) (k : SteinOpen X.A (P ⊓ Q))
    (q : ℕ) (hq : 2 ≤ q) : Subsingleton (atOpen (X:=X) M (P ⊔ Q) q) := by
  cases q with
  | zero => omega
  | succ n =>
    have h : 0 < n := by omega
    let _ := acyclic m i (n+1) (Nat.succ_pos _)
    have f := one_to_one (acyclic m k n h) (acyclic m j (n+1) (Nat.succ_pos _))
    exact (f.comp (toDerived (X:=X) M (P ⊔ Q) (n+1)).symm.injective).subsingleton

variable {U : Opens ℂ} {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1) (c : Circular U)

abbrev ringModule (A : Windows a) (hu : ‖u‖ = 1) :=
  SheafOfModules.unit (structureSheaf (atlas A hu).object)

abbrev sheafH (U : Opens ℂ) (q : ℕ) := Bump.H (ringModule A hu) (domain A hu U) q
abbrev sheafModule (U : Opens ℂ) (q : ℕ) : Module ℂ (sheafH A hu U q) :=
  Bump.scalars (ringModule A hu) (domain A hu U) q

include c in
theorem higher_coherent {M : SheafOfModules.{0} (structureSheaf (atlas A hu).object)}
    (m : Coherent M) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Bump.H M (domain A hu U) q) :=
  higher_pair (X:=OkaSpace.analytic (complexSpace A hu)) ((coherent_iff_oka M).mp m)
    ((Bump.open_stein_iff (complexSpace A hu)).mpr (first_stein A hu U))
    ((Bump.open_stein_iff (complexSpace A hu)).mpr (second_stein A hu U))
    ((Bump.open_stein_iff (complexSpace A hu)).mpr (intersection_stein A hu c)) q hq

include c in
theorem higher (q : ℕ) (hq : 2 ≤ q) : Subsingleton (sheafH A hu U q) :=
  higher_coherent A hu c (M:=ringModule A hu) (complexSpace A hu).coherent q hq

end ANNS.ChapterIII.Kazama.Suspension
