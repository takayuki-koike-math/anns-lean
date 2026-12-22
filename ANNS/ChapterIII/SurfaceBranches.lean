module

public import ANNS.ChapterIII.LocalNormalCrossings
public import ANNS.ChapterIII.ModelTaylor
public import ANNS.ChapterIII.CrossingEquation
public import ANNS.ChapterIII.CrossingParameters

/-! # ANNS III.2.73. Two distinct prime branches at a normal crossing exhaust the parameters of a surface. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

open Crossings Along Principal IsLocalRing

theorem parameter_factor {i : model D ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
    {p : D} {s : Finset (Fin n)} {F : Along.Family R}
    (hc : InChart (zeros F) i p s) {r : LocalRing R (i.val.base p)}
    (hr : Prime r) (hd : r ∣ F.germ (i.val.base p)) :
    ∃ j ∈ s, Associated (openStalk i p r) (parameter p j) := by
  let := ((corollary_2_5 (example_2_3_domain D)).2 p).2.1
  have he := (MulEquiv.prime_iff (openStalk i p)).mpr hr
  have h : (∏ j ∈ s, parameter p j) ∈
      (Ideal.span {(pullFamily i F).germ p}).radical := by
    rw [hc.radical]
    exact Ideal.le_radical (Ideal.subset_span (mem_singleton _))
  obtain ⟨k,hk⟩ := h
  have hv : openStalk i p r ∣ (pullFamily i F).germ p := map_dvd (openStalk i p) hd
  obtain ⟨j,hj,hdj⟩ := (he.dvd_finsetProd_iff _).mp (he.dvd_of_dvd_pow
    (hv.trans (Ideal.mem_span_singleton.mp hk)))
  exact ⟨j,hj,he.irreducible.associated_of_dvd (Crossings.prime p j).irreducible hdj⟩

theorem surface_branches (h : ModeledAt R x 2) {F : Along.Family R}
    (hn : NormalAt R (zeros F) x)
    {f g : LocalRing R x} (hf : Prime f) (hg : Prime g) (hne : ¬ f ∣ g)
    (df : f ∣ F.germ x) (dg : g ∣ F.germ x) :
    maximalIdeal (LocalRing R x) = Ideal.span {f,g} ∧
    ∀ r : LocalRing R x, Prime r → r ∣ F.germ x → f ∣ r ∨ g ∣ r := by
  obtain ⟨a,s,_,hc⟩ := hn
  have hdim := (a.modeledAt a.center_mem).unique h
  obtain ⟨m,V,i,hi,p,rfl⟩ := a
  change m = 2 at hdim
  subst m
  let e := openStalk i p
  obtain ⟨j,_,hj⟩ := parameter_factor hc hf df
  obtain ⟨k,_,hk⟩ := parameter_factor hc hg dg
  have hjk : j ≠ k := by
    rintro rfl
    exact hne ((map_dvd_iff e).mp (hj.trans hk.symm).dvd)
  have all (l : Fin 2) : l = j ∨ l = k := by omega
  constructor
  · apply le_antisymm
    · let I := Ideal.span ({f,g} : Set (LocalRing R (i.val.base p)))
      change _ ≤ I
      rw [← I.comap_map_of_bijective e.toRingHom e.bijective,← Ideal.map_le_iff_le_comap,
        map_maximalIdeal_of_surjective e.toRingHom e.surjective,parameter_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨l,rfl⟩
      rcases all l with rfl|rfl
      · exact Ideal.mem_of_dvd _ hj.dvd (Ideal.mem_map_of_mem e.toRingHom
          (Ideal.subset_span (mem_insert _ _)))
      · exact Ideal.mem_of_dvd _ hk.dvd (Ideal.mem_map_of_mem e.toRingHom
          (Ideal.subset_span (mem_insert_of_mem _ (mem_singleton _))))
    · apply Ideal.span_le.mpr
      rintro _ (rfl|hr)
      · exact hf.not_isUnit
      obtain rfl := mem_singleton_iff.mp hr
      exact hg.not_isUnit
  intro r hr dr
  obtain ⟨l,_,hl⟩ := parameter_factor hc hr dr
  rcases all l with rfl|rfl
  · exact Or.inl ((map_dvd_iff e).mp (hj.trans hl.symm).dvd)
  exact Or.inr ((map_dvd_iff e).mp (hk.trans hl.symm).dvd)

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
