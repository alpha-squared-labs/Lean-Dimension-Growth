/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionGenus
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientCubicCurveDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The component degrees and the intersection length of a projected
(2,3) curve in three-space. Two distinct spanning components already
exhaust the degree budget, including when the original pair is
reducible. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]
attribute [local instance] MvPolynomial.gradedAlgebra

omit [IsAlgClosed k] in
theorem projectedPair_homogeneousIdeal {n : ℕ} {Q G : Poly k n} (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3) :
    (Ideal.span {Q,G}).IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
  apply Ideal.homogeneous_span
  rintro p (rfl | h)
  · exact ⟨2,hq⟩
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨3,hg⟩

omit [IsAlgClosed k] in
private theorem spanningPrime_projective {Q G : Poly k 4} (hq : Q.IsHomogeneous 2)
    (hg : G.IsHomogeneous 3) {I : Ideal (Poly k 4)} (min : I∈(Ideal.span {Q,G}).minimalPrimes)
    (spans : ∀ F∈I,F.IsHomogeneous 1 → F=0) : IsProjectiveIdeal I := by
  have graded := homogeneous_minimal_prime (projectedPair_homogeneousIdeal hq hg) min
  exact ⟨fun _ h t ↦ homogeneousComponent_mem_of_mem graded h t,min.isPrime,
    0,fun hx ↦ X_ne_zero 0 (spans _ hx (isHomogeneous_X ..))⟩

/-- Each minimal prime over an irreducible quadric and a coprime
cubic gives a genuine projective curve of positive degree. The
homogeneous vertex alone cannot be a component. -/
theorem projectedCubic_minimalPrime_curve {Q G : Poly k 4} (hq : Q.IsHomogeneous 2)
    (hg : G.IsHomogeneous 3) (irr : Irreducible Q) (coprime : IsRelPrime Q G)
    (P : Ideal (Poly k 4)) (min : P∈(Ideal.span {Q,G}).minimalPrimes) :
    IsProjectiveIdeal P ∧ ∃ d,0<d ∧ DimDegree P 1 d := by
  let A := Ideal.span {Q}
  have projectiveQ := projectiveIdeal_of_irreducibleForm (N:=3) hq irr (by decide)
  let _ : A.IsPrime := projectiveQ.2.1
  let _ : P.IsPrime := min.isPrime
  have proper : G∉A := fun h ↦ irr.isRelPrime_iff_not_dvd.mp coprime (Ideal.mem_span_singleton.mp h)
  have sep : Ideal.span {Q,G}=A ⊔ Ideal.span {G} := Ideal.span_insert ..
  have dim := section_minimalPrime_dimension A proper P (sep ▸ min)
  have quadDegree := hypersurface_dimDegree (d:=2) hq irr.ne_zero (by decide)
  rw [coneDimension_of_dimDegree _ projectiveQ quadDegree] at dim
  have vertexFree : ∃ i : Fin 4,X i∉P := by
    by_contra! all
    have finite : (zeroLocus k P).Finite := (Set.finite_singleton (0 : Vec k 4)).subset (by
      intro x hx
      exact funext fun i ↦ (eval_X i).symm.trans (show eval x (X i)=0 from hx _ (all i)))
    have upper := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus] at upper
    have bound := add_le_add_right upper 1
    rw [add_comm 1 (ringKrullDim _),dim] at bound
    norm_num at bound
  have graded := homogeneous_minimal_prime (projectedPair_homogeneousIdeal hq hg) min
  have projective : IsProjectiveIdeal P := ⟨fun _ h t ↦ homogeneousComponent_mem_of_mem graded h t,
    min.isPrime,vertexFree⟩
  obtain ⟨m,d,pos,degree⟩ := projectiveIdeal_has_dimDegree P projective
  rw [coneDimension_of_dimDegree _ projective degree] at dim
  have eq : m+1+1=2+1 := by exact_mod_cast dim
  have eq' : m=1 := by omega
  exact ⟨projective,d,pos,eq' ▸ degree⟩

/-- Two distinct spanning components of a coprime (2,3) section
have degree three each and are its only minimal primes. The degree
sum accounts for all components before reduction. -/
theorem projectedCubic_twoSpanningComponents {Q G : Poly k 4}
    (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3) (nz : Q≠0) (coprime : IsRelPrime Q G)
    (I J : Ideal (Poly k 4)) (minI : I∈(Ideal.span {Q,G}).minimalPrimes)
    (minJ : J∈(Ideal.span {Q,G}).minimalPrimes) (distinct : I≠J)
    (spanI : ∀ L∈I,L.IsHomogeneous 1 → L=0) (spanJ : ∀ L∈J,L.IsHomogeneous 1 → L=0) :
    (Ideal.span {Q,G}).minimalPrimes={I,J} ∧ DimDegree I 1 3 ∧ DimDegree J 1 3 := by
  classical
  let D := Ideal.span {Q,G}
  have ip := spanningPrime_projective hq hg minI spanI
  have irr := quadric_irreducible_in_nondegenerate_ideal I ip spanI
    (minI.le (Ideal.subset_span (Set.mem_insert _ _))) hq nz
  let T := D.minimalPrimes
  let _ := (D.finite_minimalPrimes_of_isNoetherianRing).fintype
  have pure (z : T) := projectedCubic_minimalPrime_curve hq hg irr coprime z.val z.property
  choose e pos deg using fun z : T ↦ (pure z).2
  have inc (u v : T) (ne : u≠v) : ¬u.val≤v.val := fun le ↦
    ne (Subtype.ext (le.antisymm (v.property.2 u.property.1 le)))
  have total := componentDegree_sum_le D (projectedCubic_dimDegree hq hg nz coprime)
    (fun z : T ↦ z.val) (fun z ↦ z.property.le) (fun z ↦ (pure z).1) inc e deg
  have cap (S : Finset T) : ∑ z∈S,e z≤6 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans total
  let i : T := ⟨I,minI⟩
  let j : T := ⟨J,minJ⟩
  have ne : i≠j := fun h ↦ distinct (congrArg Subtype.val h)
  have lowerI := nondegenerateSpaceCurve_degreeLower I (pure i).1 (deg i) spanI
  have lowerJ := nondegenerateSpaceCurve_degreeLower J (pure j).1 (deg j) spanJ
  have pair : e i+e j≤6 := by simpa [ne] using cap {i,j}
  have ei : e i=3 := by omega
  have ej : e j=3 := by omega
  have exhaust (z : T) : z=i ∨ z=j := by
    by_contra! h
    have three : e z+(e i+e j)≤6 := by simpa [h.1,h.2,ne] using cap {z,i,j}
    have := pos z
    omega
  refine ⟨Set.Subset.antisymm (fun P hp ↦ ?_) (Set.insert_subset minI (Set.singleton_subset_iff.mpr minJ)),
    ei ▸ deg i,ej ▸ deg j⟩
  rcases exhaust ⟨P,hp⟩ with e | e
  · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val e))
  · exact Set.mem_insert_iff.mpr (.inr (congrArg Subtype.val e))

/-- For a reduced (2,3) section with two distinct spanning
components, the coordinate Hilbert function of their intersection
is five in all degrees at least five. No parametrization, tangency
or transversality of either cubic is assumed. -/
theorem projectedCubic_spanningIntersectionFive {Q G : Poly k 4}
    (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3) (nz : Q≠0) (coprime : IsRelPrime Q G)
    (reduced : (Ideal.span {Q,G}).IsRadical) (I J : Ideal (Poly k 4))
    (minI : I∈(Ideal.span {Q,G}).minimalPrimes) (minJ : J∈(Ideal.span {Q,G}).minimalPrimes)
    (distinct : I≠J) (spanI : ∀ L∈I,L.IsHomogeneous 1 → L=0) (spanJ : ∀ L∈J,L.IsHomogeneous 1 → L=0)
    {t : ℕ} (large : 5≤t) : hilbertFunction (I ⊔ J) t=5 := by
  obtain ⟨primes,degI,degJ⟩ := projectedCubic_twoSpanningComponents hq hg nz coprime I J minI minJ distinct spanI spanJ
  have union : I ⊓ J=Ideal.span {Q,G} := by rw [←reduced.radical,←Ideal.sInf_minimalPrimes,primes,sInf_pair]
  have gradedI := homogeneous_minimal_prime (projectedPair_homogeneousIdeal hq hg) minI
  have gradedJ := homogeneous_minimal_prime (projectedPair_homogeneousIdeal hq hg) minJ
  have ip := spanningPrime_projective hq hg minI spanI
  have jp := spanningPrime_projective hq hg minJ spanJ
  have recurrence := projectedCurves_unionHilbert I J gradedI gradedJ t
  rw [union,nondegenerateSpaceCubic_hilbertFunction I ip degI spanI,
    nondegenerateSpaceCubic_hilbertFunction J jp degJ spanJ] at recurrence
  have hp := (projectedCubic_hilbertPolynomial hq hg nz coprime).1 t large
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat] at hp
  have eq : 6*t=hilbertFunction (Ideal.span {Q,G}) t+3 := by exact_mod_cast (sub_eq_iff_eq_add.mp hp)
  omega

/-- For a reduced proper three-space section, the five marked points
force a second actual minimal prime of the section to meet the marks.
The residual scheme and its decomposition are constructed from the
minimal primes of the given pair. -/
theorem projectedCubic_linearSection_secondComponent {n : ℕ} {Q G : Poly k n}
    (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3) (L : Vec k 4 →ₗ[k] Vec k n)
    (nz : linearPullback L Q≠0) (coprime : IsRelPrime (linearPullback L Q) (linearPullback L G))
    (reduced : (Ideal.span {linearPullback L Q,linearPullback L G}).IsRadical)
    (I : Ideal (Poly k 4)) (minI : I∈(Ideal.span {linearPullback L Q,linearPullback L G}).minimalPrimes)
    (spans : ∀ F∈I,F.IsHomogeneous 1 → F=0) (T : Finset (Point k 4)) (size : T.card=5)
    (on : ∀ p∈T,p∈idealPoints I) (singular : ∀ p∈T,L p.rep∈singularCI ![Q,G]) :
    ∃ J∈(Ideal.span {linearPullback L Q,linearPullback L G}).minimalPrimes,J≠I ∧ ∃ p∈T,p∈idealPoints J := by
  classical
  let D := Ideal.span {linearPullback L Q,linearPullback L G}
  let V := D.minimalPrimes \ {I}
  let _ := ((D.finite_minimalPrimes_of_isNoetherianRing).subset (Set.sdiff_subset : V⊆D.minimalPrimes)).fintype
  have sets : insert I V=D.minimalPrimes := by
    ext J
    by_cases eq : J=I
    · subst J; simp [D,minI]
    · simp [V,eq]
  have union : I ⊓ sInf V=D :=
    (sInf_insert (a:=I) (s:=V)).symm.trans ((congrArg sInf sets).trans (D.sInf_minimalPrimes.trans reduced.radical))
  have q := homogeneous_linearPullback L hq
  have g := homogeneous_linearPullback L hg
  have prime := spanningPrime_projective q g minI spans
  have irr := quadric_irreducible_in_nondegenerate_ideal I prime spans
    (minI.le (Ideal.subset_span (Set.mem_insert _ _))) q nz
  obtain ⟨_,d,_,degree⟩ := projectedCubic_minimalPrime_curve q g irr coprime I minI
  obtain ⟨p,hp,meet⟩ := projectedCubic_linearSection_fivePoints hq hg L nz coprime I (sInf V)
    union prime degree spans T size on singular
  by_contra! none
  have test (z : V) : ∃ f∈z.val,eval p.rep f≠0 := by
    by_contra! van
    exact none z.val z.property.1 z.property.2 p hp (fun f h ↦ van f h)
  choose f mem nonzero using test
  have member : (∏ z : V,f z)∈sInf V := by
    apply Ideal.mem_sInf.mpr
    intro P hP
    let _ : P.IsPrime := hP.1.isPrime
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨⟨P,hP⟩,Finset.mem_univ _,mem ⟨P,hP⟩⟩
  have van : eval p.rep (∏ z : V,f z)=0 := meet _ member
  rw [map_prod] at van
  exact (Finset.prod_ne_zero_iff.mpr (fun z _ ↦ nonzero z)) van

/-- On a section on which every component hitting a mark spans, the
marked-point argument gives exactly two degree-three components.
Their intersection has length five and its points are precisely
the five original marks. -/
theorem projectedCubic_linearSection_twoCubics {n : ℕ} {Q G : Poly k n}
    (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3) (L : Vec k 4 →ₗ[k] Vec k n)
    (nz : linearPullback L Q≠0) (coprime : IsRelPrime (linearPullback L Q) (linearPullback L G))
    (reduced : (Ideal.span {linearPullback L Q,linearPullback L G}).IsRadical)
    (I : Ideal (Poly k 4)) (minI : I∈(Ideal.span {linearPullback L Q,linearPullback L G}).minimalPrimes)
    (T : Finset (Point k 4)) (size : T.card=5) (on : ∀ p∈T,p∈idealPoints I)
    (singular : ∀ p∈T,L p.rep∈singularCI ![Q,G])
    (spans : ∀ P∈(Ideal.span {linearPullback L Q,linearPullback L G}).minimalPrimes,
      (∃ p∈T,p∈idealPoints P) → ∀ F∈P,F.IsHomogeneous 1 → F=0) :
    ∃ J : Ideal (Poly k 4),I≠J ∧ (Ideal.span {linearPullback L Q,linearPullback L G}).minimalPrimes={I,J} ∧
      DimDegree I 1 3 ∧ DimDegree J 1 3 ∧ DimDegree (I ⊔ J) 0 5 ∧ idealPoints (I ⊔ J)=(T:Set _) ∧
      ∀ t : ℕ,5≤t → hilbertFunction (I ⊔ J) t=5 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  have spanI := spans I minI ⟨p,hp,on p hp⟩
  obtain ⟨J,minJ,distinct,meets⟩ :=
    projectedCubic_linearSection_secondComponent hq hg L nz coprime reduced I minI spanI T size on singular
  have spanJ := spans J minJ meets
  have q := homogeneous_linearPullback L hq
  have g := homogeneous_linearPullback L hg
  obtain ⟨all,di,dj⟩ := projectedCubic_twoSpanningComponents q g nz coprime I J minI minJ distinct.symm spanI spanJ
  have length (t : ℕ) (large : 5≤t) := projectedCubic_spanningIntersectionFive q g nz coprime reduced
    I J minI minJ distinct.symm spanI spanJ large
  have deg : DimDegree (I ⊔ J) 0 5 := by
    refine ⟨Polynomial.C 5,by norm_num,by simp,by norm_num,5,fun t ht ↦ ?_⟩
    simp [length t ht]
  have union : I ⊓ J=Ideal.span {linearPullback L Q,linearPullback L G} := by
    rw [←reduced.radical,←Ideal.sInf_minimalPrimes,all,sInf_pair]
  have onJ (x : Point k 4) (hx : x∈T) : x∈idealPoints J := by
    by_contra away
    have bound := nondegenerateSpaceCubic_tangentBound I (spanningPrime_projective q g minI spanI) di spanI x (on x hx)
    rw [←curveConeTangent_inter_of_avoids I J x.rep (on x hx) away,union] at bound
    have qzero : eval x.rep (linearPullback L Q)=0 := on x hx _ (minI.le (Ideal.subset_span (Set.mem_insert _ _)))
    have gzero : eval x.rep (linearPullback L G)=0 := on x hx _
      (minI.le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    obtain ⟨a,b,nab,rel⟩ := section_dependentPolars_of_ambientJacobian Q G L x.rep (singular x hx).2
    have low := spaceSection_tangentRank_of_dependentPolars _ _ x.rep qzero gzero a b nab rel
    omega
  have common : (T:Set _)⊆idealPoints (I ⊔ J) := by
    intro x hx F hF
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hF
    rw [map_add,on x hx a ha,onJ x hx b hb,add_zero]
  obtain ⟨finite,cap⟩ := zeroDimensional_pointCount (I ⊔ J) deg
  have exactPoints := Set.eq_of_subset_of_ncard_le common (by simpa [size] using cap) finite
  exact ⟨J,distinct.symm,all,di,dj,deg,exactPoints.symm,length⟩

end DimensionGrowth
