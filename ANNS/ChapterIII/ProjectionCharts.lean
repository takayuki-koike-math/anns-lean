module

public import ANNS.ChapterIII.ProjectionValues
public import ANNS.ChapterIII.PatchQuotient

/-! # ANNS III.2.187. The full structure sheaf on the space obtained by attachment -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts

open Set Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer
variable {X Y K : AnalyticSpace} {V : Opens X}
variable {W : Type} [TopologicalSpace W] {p : TopCat.of X ⟶ TopCat.of W}

abbrev constants (X : AnalyticSpace) {W : Type} [TopologicalSpace W]
    (p : TopCat.of X ⟶ TopCat.of W) : ℂ →+* Coeff (direct X p) (⊤ : Opens W) := X.scalars

variable (r : Topology.IsQuotientMap p) (m : Models X p)

theorem cover : Evaluated.Covered (values r m) (constants X p) := by
  intro y
  obtain ⟨x,rfl⟩ := r.surjective y
  obtain ⟨V,K,q,hx,t,d,b⟩ := m x
  let a := OpenPart.inclusion (X := X) V
  obtain ⟨j,u,w,v⟩ := Evaluated.open_quotient (a := a.base) (p := p) (q := q.base)
    (OpenPart.immersion V).embedding r t.quotient
    (fun z y e => ⟨⟨y,d z y e⟩,rfl⟩) b
  have l := Evaluated.lifts_of_iso (k := j) t.structure_iso
    (Evaluated.square (W := W) (p := p) a.lift.σ w)
  let z : V := ⟨x,hx⟩
  refine ⟨K,j,l.arrow,⟨⟨u,?_⟩,?_⟩,?_,q.base z,Evaluated.square_point w z⟩
  · intro P i
    exact l.bijective (Evaluated.square_bijective (W := W) (p := p)
      a.lift.σ w v (SteinModel.open_sections V) i)
  · exact l.values t.onto a.values q.values (first_values r m)
  · exact fun z => l.constant ((a.constants z).trans (q.constants z).symm)

theorem realise [LocallyCompactSpace W] [T2Space W] [SecondCountableTopology W]
    (r : Topology.IsQuotientMap p) (m : Models X p) (t : IsProperMap p) :
    ∃ (Y : AnalyticSpace) (f : X ⟶ Y), SteinProjection f ∧
      ∀ x y, f.base x = f.base y ↔ p x = p y := by
  let Y := Evaluated.Covered.space (Y := W) (cover r m)
  let f : X ⟶ Y := ofValues p (𝟙 (direct X p)) (first_values r m) (fun _ => rfl)
  exact ⟨Y,f,⟨t,inferInstanceAs (IsIso (𝟙 (direct X p)))⟩,fun _ _ => Iff.rfl⟩

open PatchQuotient

/-- The two kinds of charts are the given analytic quotient and the
    identity on the complement of the compact support. -/
theorem models (q : OpenPart.space V ⟶ K) (t : SteinProjection q)
    (s : Supported (V := V) (Y := K) q.base) :
    Models X (PatchQuotient.map (V := V) q.base) := by
  intro x
  by_cases a : x ∈ V
  · exact ⟨V,K,q,a,t,saturated q.base,same_on q.base⟩
  obtain ⟨L,k,d⟩ := s.compact
  let U : Opens X := ⟨(Subtype.val '' L)ᶜ,(k.image continuous_subtypeVal).isClosed.isOpen_compl⟩
  have w : x ∈ U := by
    rintro ⟨z,_,rfl⟩
    exact a z.property
  have i (z : U) (y : X) (e : pt (V := V) q.base z.val = pt (V := V) q.base y) :
      z.val = y := by
    rcases (same (V := V) q.base z.val y).mp e with r | ⟨h,l,j⟩
    · exact r
    by_contra n
    exact z.property ⟨⟨z.val,h⟩,d _ _ j (fun u => n (congrArg Subtype.val u)),rfl⟩
  refine ⟨U,OpenPart.space U,𝟙 _,w,SteinProjection.identity _,?_,?_⟩
  · exact fun z y e => (i z y e) ▸ z.property
  · intro z y
    change z = y ↔ _
    exact ⟨fun h => by rw [h],fun e => Subtype.ext (i z y.val e)⟩

theorem extend (q : OpenPart.space V ⟶ K) (t : SteinProjection q)
    (s : Supported (V := V) (Y := K) q.base) :
    ∃ (Y : AnalyticSpace) (f : X ⟶ Y), SteinProjection f ∧
      ∀ x y, f.base x = f.base y ↔ x = y ∨
        ∃ (i : x ∈ V) (j : y ∈ V), q.base ⟨x,i⟩ = q.base ⟨y,j⟩ := by
  let := s.locally_compact
  let := s.hausdorff
  let := s.countable
  obtain ⟨Y,f,g,e⟩ := realise (p := PatchQuotient.map (V := V) q.base)
    (quotient (V := V) q.base) (models q t s) s.proper
  exact ⟨Y,f,g,fun x y => (e x y).trans (same (V := V) q.base x y)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts
