module

public import ANNS.ChapterIII.CoordinateIdeals
public import ANNS.ChapterIII.LocalParametrization

/-! # ANNS III.2.43. Analyticity and irreducibility in the ANNS lattice of germs on a domain -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Euclidean

open Atlas Oka.AnalyticSheaf
open scoped HolStalk

variable {p : D} {S Y : Set D} {W : Opens D}

open Branches

theorem analytic_iff (p : D) (S : Set D) :
    Analytic (model D) p (setGerm (model D) p S) ↔
    Oka.Second.AnalyticSetAt (ambient S) p.val := by
  constructor
  · rintro ⟨W,hp,k,s,he⟩
    refine ⟨k,fun i ↦ extend W (s i),fun i ↦ analytic hp (s i),?_⟩
    apply (eventually_ambient p).mpr
    filter_upwards [W.isOpen.mem_nhds hp,setGerm_eq.mp he] with y hy hy'
    refine (image_mem y).trans ((Iff.symm hy').trans ((zeros_iff (R := model D) s hy).trans ?_))
    exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0) (value hy (s i)).symm)
  rintro ⟨k,f,hf,he⟩
  have hA : ∀ᶠ y in 𝓝 p, ∀ i, AnalyticAt ℂ (f i) y.val :=
    (eventually_ambient p).mp (Filter.eventually_all.mpr (fun i ↦ (hf i).eventually_analyticAt))
  obtain ⟨T,ht,ho,hp⟩ := mem_nhds_iff.mp hA
  let W : Opens D := ⟨T,ho⟩
  let s (i : Fin k) := (domain D).ofGood W (fun x ↦ f i x)
    (fun y hy ↦ (domain_iff (u := f i) (fun _ ↦ rfl)).mpr (ht hy i))
  refine ⟨W,hp,k,s,setGerm_eq.mpr ?_⟩
  filter_upwards [(eventually_ambient p).mp he, W.isOpen.mem_nhds hp] with y hy he'
  have hy' : y ∈ S ↔ ∀ i, f i y.val = 0 := (image_mem y).symm.trans hy
  rw [hy',zeros_iff (R := model D) s he']
  refine forall_congr' fun i ↦ ?_
  exact iff_of_eq (congrArg (· = 0) (Atlas.value (A := domain D) (s i) ⟨y,he'⟩))

theorem irreducible_iff (p : D) (S : Set D) :
    Branches.Irreducible (model D) p (setGerm (model D) p S) ↔
      Oka.Second.AnalyticSetAt (ambient S) p.val ∧ (Oka.Third.ideal (ambient S) p.val).IsPrime := by
  have h := example_2_31_i (example_2_3_domain D)
  exact ⟨fun he ↦ ⟨(analytic_iff p S).mp he.1,(prime_iff p S).mp (he.prime h)⟩,
    fun he ↦ of_prime h ((analytic_iff p S).mpr he.1) ((prime_iff p S).mpr he.2)⟩

theorem contains (h : Branches.Irreducible (model D) p (setGerm (model D) p S)) :
    p ∈ S := by
  obtain ⟨ha,_⟩ := (irreducible_iff p S).mp h
  by_contra hn
  have hh := Oka.Third.analytic_away ha (mt (image_mem p).mp hn)
  apply h.2.1
  change setGerm (model D) p S = setGerm (model D) p ∅
  apply setGerm_eq.mpr
  filter_upwards [(eventually_ambient p).mp hh] with y hy
  exact iff_of_false (mt (image_mem y).mpr hy) id

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
