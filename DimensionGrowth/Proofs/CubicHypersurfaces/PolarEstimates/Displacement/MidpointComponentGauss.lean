/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankOnCubic
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalGaussNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The Gauss image on a top component of the exceptional midpoint locus.
The polar and singular sets are too small to contain a whole component;
the two remaining possibilities bound its affine gradient image by three. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

private theorem prime_over_cover {k : Type} [Field k] {n : ℕ} {S U V : Set (Vec k n)}
    {P : Ideal (Poly k n)} (prime : P.IsPrime) (le : vanishingIdeal k S≤P) (cover : S⊆U∪V) :
    vanishingIdeal k U≤P ∨ vanishingIdeal k V≤P := by
  by_contra! absent
  obtain ⟨f,hf,nf⟩ := not_le_iff_exists_mem_notMem.mp absent.1
  obtain ⟨g,hg,ng⟩ := not_le_iff_exists_mem_notMem.mp absent.2
  apply (prime.mem_or_mem (x:=f) (y:=g) (le ?_)).elim nf ng
  intro x hx
  rw [map_mul]
  exact (cover hx).elim (fun h ↦ mul_eq_zero_of_left (hf x h) _) (fun h ↦ mul_eq_zero_of_right _ (hg x h))

private theorem affineDim_ge_succ_of_not_dimAtMost {k : Type} [Field k] [IsAlgClosed k]
    {n a : ℕ} (S : Set (Vec k n)) (large : ¬dimAtMost S a) : (a+1:ℕ)≤affineDim S := by
  have dim := dimAtMost_of_affineDim_le S ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n))
  rcases dim with empty | ⟨e,eq,_⟩
  · exact (large (Or.inl empty)).elim
  have nat : a+1≤e := by
    by_contra! low
    exact large (Or.inr ⟨e,eq,by omega⟩)
  exact eq ▸ (by exact_mod_cast nat)

/-- The affine gradient image of each top component has dimension
at most three. This also covers components on which some of the
actual displacements are singular points of the cubic. -/
theorem exceptionalMidpoint_componentGradient (cuts : Claim.codimFourShifts)
    {K : Type} [Field K] [CharZero K] {n b : ℕ} {F : Poly K n}
    (hn : 10≤n) (ambient : n=b+6) (geo : geoForm 3 F) (cod : singularCodim F 4)
    (vertexDim : n-effective F<b) {C : Set (Vec (Alg K) n)}
    (comp : topComponent (exceptionalT (geometric F) b) C (n-2)) :
    dimAtMost (gradientAt (geometric F) '' C) 3 := by
  let k := Alg K
  let G := geometric F
  let P := vanishingIdeal k C
  let T := exceptionalT G b
  let J := {h : Vec k n | ↑(b+3)≤affineDim (polarInfinity G h)}
  let B := singularCone G ∪ J
  let R := {h : Vec k n | eval h G=0 ∧ (hessian G h).rank≤4}
  let Γ := {v : Vec k n | v≠0 ∧ ¬dimAtMost (cubicGaussDirection G v) (b+1:ℕ)}
  let H := gradientAt G ⁻¹' Γ
  have upper (h : n-effective G<b+1) (sing : dimAtMost (singularCone G) (b+1:ℕ)) : dimAtMost Γ 3 :=
    maximalGaussNormals_dimension (geo.1.map _) geo.2 (by omega) sing h
  obtain ⟨s,eq,ar⟩ := cod
  have sv : s=b+1 := by omega
  have sin : dimAtMost (singularCone G) (b+1:ℕ) := Or.inr ⟨s,eq,by omega⟩
  have boundΓ := upper (by rw [show effective G=effective F from effective_baseChange F]; omega) sin
  obtain ⟨_,_,_,polar⟩ := cuts K n b F hn ambient geo ⟨s,eq,ar⟩ vertexDim
  have jd : dimAtMost J (n-3:ℕ) := by
    rcases polar with empty | ⟨_,cap⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le J cap
  have sd : dimAtMost B (n-3:ℕ) := dimAtMost_union (Or.inr ⟨s,eq,by omega⟩) jd
  have le : vanishingIdeal k T≤P := fun f hf x hx ↦ comp.2.2.2 hx f hf
  have cover : T⊆B∪(R∪H) := by
    intro h ht
    by_cases nz : gradientAt G h≠0
    · rcases exceptionalMidpoint_smooth_alternatives (geo.1.map _) ambient sin h nz ht with jump | low | fibre
      · exact Or.inl (Or.inr (affineDim_ge_succ_of_not_dimAtMost _ jump))
      · exact Or.inr (Or.inl ⟨ht.1,low⟩)
      · exact Or.inr (Or.inr ⟨nz,fibre⟩)
    · exact Or.inl (Or.inl ⟨ht.1,fun i ↦ congrFun (not_ne_iff.mp nz) i⟩)
  rcases prime_over_cover comp.2.1 le cover with below | rest
  · have dim : affineDim C≤affineDim B := ringKrullDim_le_of_surjective (Ideal.Quotient.factor below)
      (Ideal.Quotient.factor_surjective _)
    have impossible := dim.trans (affineDim_le_of_dimAtMost sd)
    rw [comp.2.2.1] at impossible
    have : n-2≤n-3 := by exact_mod_cast impossible
    omega
  rcases prime_over_cover comp.2.1 rest (Set.Subset.rfl : R∪H⊆R∪H) with rank | normal
  · apply dimAtMost_of_affineDim_le
    rw [←comp.1]
    exact cubicRankLocus_componentGradient (geo.1.map _) 3 P comp.2.1 rank
  · have polynomials : vanishingIdeal k Γ ≤ vanishingIdeal k (gradientAt G '' C) := by
      rintro f hf _ ⟨x,hx,rfl⟩
      let q := aeval (R:=k) (fun i ↦ pderiv i G) f
      have van : q∈vanishingIdeal k H := by
        intro y hy
        change (aeval (R:=k) y) ((aeval (fun i ↦ pderiv i G)) f)=0
        rw [comp_aeval_apply]
        exact hf _ hy
      have value := normal van x hx
      change (aeval (R:=k) x) ((aeval (fun i ↦ pderiv i G)) f)=0 at value
      rw [comp_aeval_apply] at value
      exact value
    apply dimAtMost_of_affineDim_le
    exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor polynomials)
      (Ideal.Quotient.factor_surjective _)).trans (affineDim_le_of_dimAtMost boundΓ)

/-- Restricting normals to the hyperplane preserves the dimension bound,
including all scalar representatives of each smooth tangent hyperplane. -/
theorem exceptionalMidpoint_sectionGauss (cuts : Claim.codimFourShifts)
    {K : Type} [Field K] [CharZero K] {n m b : ℕ} {F : Poly K n}
    (hn : 10≤n) (ambient : n=b+6) (geo : geoForm 3 F) (cod : singularCodim F 4)
    (vertexDim : n-effective F<b) {C : Set (Vec (Alg K) n)}
    (comp : topComponent (exceptionalT (geometric F) b) C (n-2))
    (L : Vec (Alg K) m →ₗ[Alg K] Vec (Alg K) n)
    (sectionImage : L '' {x | eval x (linearPullback L (geometric F))=0}=C) :
    dimAtMost (gaussCone (linearPullback L (geometric F))) 3 := by
  let P := linearPullback L (geometric F)
  let S := gradientAt (geometric F) '' C
  let q (i : Fin m) : Poly (Alg K) (n+0) := ∑ j, MvPolynomial.C (L.toMatrix' j i) * X (j.castAdd 0)
  have dim := exceptionalMidpoint_componentGradient cuts hn ambient geo cod vertexDim comp
  have bound : dimAtMost (parametrizedImage S q) 3 := by
    apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension S q).trans (by simpa using affineDim_le_of_dimAtMost dim)
  apply dimAtMost_subset _ bound
  rintro v ⟨x,hx,_,a,normal⟩
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
  have hp : P.IsHomogeneous 3 := homogeneous_linearPullback L (geo.1.map _)
  have scaled : eval (s • x) P=0 := by rw [hp.eval_smul,show eval x P=0 from hx,mul_zero]
  have inside : L (s • x)∈C := sectionImage ▸ Set.mem_image_of_mem L scaled
  refine ⟨gradientAt (geometric F) (L (s • x)),⟨_,inside,rfl⟩,Fin.elim0,?_⟩
  funext i
  change eval (Fin.append (gradientAt (geometric F) (L (s • x))) Fin.elim0) (q i)=v i
  simp only [q,map_sum,map_mul,eval_C,eval_X,Fin.append_left]
  rw [show ∑ j,L.toMatrix' j i*gradientAt (geometric F) (L (s • x)) j=gradientAt P (s • x) i from
    (Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..)).trans (gradientAt_linearPullback L _ _ i).symm,
    cubicGradient_smul hp,Pi.smul_apply,smul_eq_mul,root]
  exact (normal i).symm

/-- It suffices to classify integral cubics whose singular cone has
codimension three in the vector space and whose Gauss cone has
dimension at most three. The smaller singular loci have at most four
effective variables in the very frame used for the hyperplane section. -/
theorem topShiftComponents_of_extremalSections
    (cuts : Claim.codimFourShifts) (minimal : Claim.minimalDegree)
    (classify : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (m b : ℕ) (G : Poly k m),
      m=b+5 → G.IsHomogeneous 3 → Irreducible G → affineDim (singularCone G)=(b+2:ℕ) →
      dimAtMost (gaussCone G) 3 → effective G≤6) : Claim.topShiftComponents := by
  apply topShiftComponents_of_integralSections cuts minimal
  intro K _ _ n b F hn ambient geo cod vertexDim C comp _ L _ _ G sectionImage irr sing
  have hom : G.IsHomogeneous 3 := homogeneous_linearPullback L (geo.1.map _)
  have image := exceptionalMidpoint_sectionGauss cuts hn ambient geo cod vertexDim comp L sectionImage
  have size : n-1=b+5 := by omega
  rcases cubicGaussSurface_sectionCases size hom irr sing image with small | extremal
  · exact small.trans (by decide)
  · exact classify (Alg K) (n-1) b G size hom irr extremal image

end DimensionGrowth
