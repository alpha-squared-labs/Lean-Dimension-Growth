/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurveEndomorphism
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteEquationDescent

/-! A principal parameter stratum and any marked geometric point descend
together to a finite field. The chart recovers its full ideal after scalar
extension and has a degree-one point at the original coordinates. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [Fintype k] {p : ℕ}
local notation "Ω" => Alg k

omit [Fintype k] in
/-- The geometric parameter set is preserved when the ideal and the
principal inequation extend to the prescribed geometric equations. -/
theorem principalParameterLocus_of_baseChange {K : Type} [Field K] [Algebra K (Alg k)]
    (I : Ideal (Poly K p)) (g : Poly K p) (J : Ideal (Poly Ω p)) (h : Poly Ω p)
    (idealEq : I.map (MvPolynomial.map (algebraMap K Ω)) = J)
    (cutEq : MvPolynomial.map (algebraMap K Ω) g = h) :
    principalParameterLocus (k:=k) I g = {z ∈ zeroLocus Ω J | eval z h ≠ 0} := by
  ext z
  have cut : aeval z g = eval z h := cutEq ▸ eval₂_eq_eval_map (algebraMap K Ω) z g
  change (I ≤ RingHom.ker (aeval z).toRingHom ∧ _) ↔ J ≤ RingHom.ker (eval z) ∧ _
  rw [← idealEq,Ideal.map_le_iff_le_comap,cut]
  exact and_congr_left fun _ ↦ forall₂_congr fun f _ ↦
    (congrArg (· = 0) (eval₂_eq_eval_map (algebraMap K Ω) z f)).to_iff

/-- The field of definition of the principal chart and marked point may
be required to contain any finite set of additional coefficients. -/
theorem pointedPrincipalParameter_descent_withCoefficients (extra : Finset Ω) (J : Ideal (Poly Ω p)) (h : Poly Ω p)
    (z : Vec Ω p) (on : z ∈ zeroLocus Ω J) (nz : eval z h ≠ 0) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧ (∀ c ∈ extra, c ∈ K) ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p),
        I.map (MvPolynomial.map (algebraMap K Ω)) = J ∧ MvPolynomial.map (algebraMap K Ω) g = h ∧
        ∃ a : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K,
          extendVec (algebraMap K Ω) (principalPolynomialPointsEquiv I g a).val = z := by
  classical
  obtain ⟨gens,span⟩ := J.fg_of_isNoetherianRing
  let polys := insert h gens
  let coeffs := (polys.biUnion fun f ↦ f.coeffs) ∪ Finset.univ.image z
  let K := IntermediateField.adjoin k ((coeffs ∪ extra : Finset Ω) : Set Ω)
  have contains (c : Ω) (hc : c ∈ coeffs) : c ∈ K :=
    IntermediateField.subset_adjoin k _ (Finset.mem_union_left _ hc)
  have : FiniteDimensional k K := IntermediateField.finiteDimensional_adjoin
    (fun c _ ↦ Algebra.IsIntegral.isIntegral (R:=k) c)
  let φ := MvPolynomial.map (σ:=Fin p) (algebraMap K Ω)
  have lift (f) (hf : f ∈ polys) : f ∈ Set.range φ := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c,contains c (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨f,hf,hc⟩))⟩,rfl⟩
  obtain ⟨g,cut⟩ := lift h (Finset.mem_insert_self ..)
  let I := J.comap φ
  have idealEq : I.map φ = J := by
    refine le_antisymm (Ideal.map_comap_le) ?_
    rw [← span]
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨v,eq⟩ := lift f (Finset.mem_insert_of_mem hf)
    have mem : φ v ∈ J := by rw [eq,← span]; exact Ideal.subset_span hf
    exact eq ▸ Ideal.mem_map_of_mem φ (show v ∈ I from mem)
  let w : Vec K p := fun i ↦ ⟨z i,contains _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))⟩
  have ev (f : Poly K p) : algebraMap K Ω (aeval w f) = eval z (φ f) :=
    (MvPolynomial.comp_aeval_apply w (Algebra.ofId K Ω) f).trans (eval₂_eq_eval_map (algebraMap K Ω) z f)
  have zeros (f) (hf : f ∈ I) : aeval w f = 0 :=
    (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mp ((ev f).trans (on _ hf))
  have ne : aeval w g ≠ 0 := fun hv ↦ nz (by rw [← cut,← ev,hv,map_zero])
  let pt := (principalPolynomialPointsEquiv (L:=K) I g).symm ⟨w,zeros,ne⟩
  refine ⟨K,inferInstance,Finite.of_equiv _ (Module.finBasis k K).equivFun.toEquiv.symm,
    fun c hc ↦ IntermediateField.subset_adjoin k _ (Finset.mem_union_right _ hc),I,g,idealEq,cut,pt,?_⟩
  rw [show principalPolynomialPointsEquiv I g pt = ⟨w,zeros,ne⟩ from Equiv.apply_symm_apply ..]
  rfl

/-- The marked point, scheme-theoretic equations and cut can all be
defined over one finite intermediate field, without changing the stratum. -/
theorem pointedPrincipalParameter_descent (J : Ideal (Poly Ω p)) (h : Poly Ω p)
    (z : Vec Ω p) (on : z ∈ zeroLocus Ω J) (nz : eval z h ≠ 0) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p),
        I.map (MvPolynomial.map (algebraMap K Ω)) = J ∧ MvPolynomial.map (algebraMap K Ω) g = h ∧
        ∃ a : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K,
          extendVec (algebraMap K Ω) (principalPolynomialPointsEquiv I g a).val = z := by
  obtain ⟨K,fd,fin,_,model⟩ := pointedPrincipalParameter_descent_withCoefficients ∅ J h z on nz
  exact ⟨K,fd,fin,model⟩

/-- The evaluation on the descended chart has residue degree one. -/
theorem principalParameter_rationalPoint_degree {K : Type} [Field K] [Finite K] {p : ℕ}
    (I : Ideal (Poly K p)) (g : Poly K p)
    [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]
    (a : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K) :
    residueDegree (Spec.algebraMap K _) (affineEvaluationClosedPoint a).val = 1 := by
  let f := Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))
  let v := Spec.homEquivAlgHom.symm a
  let c := fieldValuedPointsEquiv f K v
  have dvd := (isClosed_and_dvd_of_residueEmbeddings f K c.1 c.2).2
  exact Nat.dvd_one.mp (Module.finrank_self K ▸ dvd)

end DimensionGrowth.Deligne
