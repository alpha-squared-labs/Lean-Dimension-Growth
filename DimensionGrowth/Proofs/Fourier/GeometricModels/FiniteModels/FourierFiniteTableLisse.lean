/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
public import StacksFrontier.AlgebraicGeometry.Discriminant.NormDifferent
import all StacksFrontier.AlgebraicGeometry.Discriminant.DiscriminantSheaf
import TauCeti.Algebra.MvPolynomial.Degrees
import StacksFrontier.RingTheory.TotallySplit.PrimeSpectrum

/-! A uniform principal étale locus for finite free parameter algebras. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.Discriminant
open scoped TensorProduct Classical
namespace DimensionGrowth.Fourier.FiniteTable
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 800000

section Algebraic

variable {K : Type} [CommRing K] {p d b : ℕ}

/-- The trace pairing written as traces of products of multiplication matrices.
The coefficients can be taken before quotienting by the ideal of a component. -/
def equation (c : Fin d → Fin d → Fin d → Poly K p) : Poly K p :=
  Matrix.det (Matrix.of fun i j : Fin d ↦
    ∑ h : Fin d, ∑ t : Fin d, c i t h * c j h t)

/-- The exceptional equation has degree at most twice the table degree
times the rank, over every field. -/
theorem equation_degree (c : Fin d → Fin d → Fin d → Poly K p) (bound : ∀ i j h, (c i j h).totalDegree ≤ b) :
    (equation c).totalDegree ≤ d*(b+b) := by
  unfold equation
  apply (totalDegree_det_le (d:=b+b) _).trans_eq (by rw [Fintype.card_fin])
  intro i j
  rw [Matrix.of_apply]
  apply totalDegree_finsetSum_le
  intro h _
  apply totalDegree_finsetSum_le
  intro t _
  exact (totalDegree_mul ..).trans (Nat.add_le_add (bound ..) (bound ..))

/-- A table over integer parameter coefficients supplies a single equation
before specialization, even when the characteristic changes. -/
theorem equation_map {L : Type} [CommRing L] (φ : K →+* L) (c : Fin d → Fin d → Fin d → Poly K p) :
    MvPolynomial.map φ (equation c) = equation (fun i j l ↦ MvPolynomial.map φ (c i j l)) := by
  rw [equation, RingHom.map_det, equation]
  congr 1
  apply Matrix.ext
  intro i j
  change MvPolynomial.map φ (∑ h, ∑ t, c i t h * c j h t) = _
  simp only [map_sum, map_mul, Matrix.of_apply]

variable (I : Ideal (Poly K p))
variable (A : Type) [CommRing A]
variable [Algebra (Poly K p ⧸ I) A]
variable (e : Module.Basis (Fin d) (Poly K p ⧸ I) A)
variable (c : Fin d → Fin d → Fin d → Poly K p)
variable (tableFacts : ∀ i j h, Ideal.Quotient.mk I (c i j h) = e.repr (e i * e j) h)

include tableFacts in
theorem equation_specializes : Ideal.Quotient.mk I (equation c) = Algebra.discr (Poly K p ⧸ I) e := by
  rw [equation, RingHom.map_det, Algebra.discr_def]
  congr 1
  ext i j
  change (Ideal.Quotient.mk I) (∑ h, ∑ t, c i t h * c j h t) = _
  simp only [map_sum, map_mul, tableFacts, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace e, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Algebra.leftMulMatrix_eq_repr_mul]

include tableFacts in
/-- After arbitrary scalar extension, the exceptional equation is invertible
exactly when the finite free algebra is étale. -/
theorem etale_baseChange_iff (S : Type) [CommRing S] [Algebra (Poly K p ⧸ I) S] :
    Algebra.Etale S (S ⊗[(Poly K p ⧸ I)] A) ↔ IsUnit (algebraMap (Poly K p ⧸ I) S (Ideal.Quotient.mk I (equation c))) := by
  let := Module.Free.of_basis e
  let := Module.Finite.of_basis e
  let J := algebraDiscriminantIdeal S (S ⊗[(Poly K p ⧸ I)] A)
  have unitI : J = ⊤ ↔ IsUnit (algebraMap (Poly K p ⧸ I) S (Ideal.Quotient.mk I (equation c))) := by
    unfold J
    rw [← algebraDiscriminantIdeal_map, algebraDiscriminantIdeal_eq_span_discr e, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_eq_top, equation_specializes I A e c tableFacts]
  exact (Iff.intro (algebraDiscriminantIdeal_eq_top_of_etale S (S ⊗[(Poly K p ⧸ I)] A))
    (etale_of_algebraDiscriminantIdeal_eq_top S (S ⊗[(Poly K p ⧸ I)] A))).trans unitI

include tableFacts in
/-- Generic étaleness implies that the explicit equation survives the
component ideal. -/
theorem equation_notMem [I.IsPrime]
    (generic : Algebra.Etale (FractionRing (Poly K p ⧸ I)) (FractionRing (Poly K p ⧸ I) ⊗[(Poly K p ⧸ I)] A)) :
    equation c ∉ I := by
  have h := (etale_baseChange_iff I A e c tableFacts (FractionRing (Poly K p ⧸ I))).mp generic
  intro mem
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr mem, map_zero] at h
  exact not_isUnit_zero h

include tableFacts in
/-- The base change to this principal chart is finite étale in every
characteristic, even for algebras given with several generators. -/
theorem on_principalChart :
    let S := Localization.Away (Ideal.Quotient.mk I (equation c))
    Module.Finite S (S ⊗[(Poly K p ⧸ I)] A) ∧ Algebra.Etale S (S ⊗[(Poly K p ⧸ I)] A) := by
  let S := Localization.Away (Ideal.Quotient.mk I (equation c))
  let := Module.Finite.of_basis e
  exact ⟨inferInstanceAs (Module.Finite S (S ⊗[(Poly K p ⧸ I)] A)),(etale_baseChange_iff I A e c tableFacts S).mpr
    (IsLocalization.Away.algebraMap_isUnit _)⟩

/-- The geometric fibre of a finite étale algebra with a specified basis
has exactly as many points as the rank of that basis. -/
theorem geometricCard {S T Ω : Type} [CommRing S] [CommRing T] [Algebra S T]
    [Algebra.Etale S T] [Field Ω] [IsAlgClosed Ω] [Algebra S Ω]
    (basis : Module.Basis (Fin d) S T) : Nat.card (T →ₐ[S] Ω) = d := by
  rw [Nat.card_congr (AlgHom.liftEquiv S Ω T Ω), Algebra.IsFiniteSplit.natCard_algHom_eq_finrank,
    Module.finrank_eq_card_basis (basis.baseChange Ω), Fintype.card_fin]

section DirectImage

open Stacks.EtaleCohomology
variable {k R Λ S T : Type} [Field k] [Fintype k] [CommRing R] [Field Λ] [Finite Λ]
variable [CommRing S] [CommRing T] [Nontrivial T] [Algebra k T] [Algebra S T]
variable [Algebra (Poly K p ⧸ I) S] (pres : T ≃ₐ[S] S ⊗[Poly K p ⧸ I] A)
variable (q : R →+* Λ) (u : T) (et : Algebra.Etale T (KummerSign.Cover u)) (r : T) (χ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (hT : B.Contains (Spec (.of T))) (hS : B.Contains (Spec (.of S)))
    (π : B.obj (Spec (.of T)) hT ⟶ B.obj (Spec (.of S)) hS)
local notation "Y₁" => B.obj (Spec (.of S)) hS
local notation "M₁" => ModuleCat.{1} Λ
local instance finiteTableLimits : CategoryTheory.Limits.HasLimitsOfSize.{0,0} (M₁) :=
  CategoryTheory.Limits.hasLimitsOfSizeOfUnivLE _
local instance finiteTableColimits : CategoryTheory.Limits.HasColimitsOfSize.{0,0} (M₁) :=
  CategoryTheory.Limits.hasColimitsOfSizeOfUnivLE _
local notation "F₁" => finiteEtaleSignedCoefficient q u et r χ
local notation "G₁" => (SmallEtale.sheafEquiv B (Spec (.of T)) hT (M₁)).inverse.obj (F₁)
local notation "H₁" => (B.smallPushforward π (M₁)).obj (G₁)

include tableFacts pres in
/-- On every base change on which the explicit discriminant is invertible,
the original signed direct image is locally constant. Its geometric stalk
rank is the table rank for every character. -/
theorem signedDirectImage (good : IsUnit (algebraMap (Poly K p ⧸ I) S (Ideal.Quotient.mk I (equation c))))
    (unit : IsUnit u) (two : IsUnit (2:T)) (projection : B.inclusion.map π = Spec.algebraMap S T) :
    @Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ _ _ _ (SmallEtale.topology B (Y₁).obj hS)
       (SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B Λ (Y₁)) (H₁) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : S →+* Ω),
        EtaleStalkRank.rank B (Y₁) Λ (H₁) {residueField := Ω, hom := Spec.map (CommRingCat.ofHom φ)} = d := by
  let := Module.Finite.of_basis e
  have := (etale_baseChange_iff I A e c tableFacts S).mpr good
  let fin : Module.Finite S T := Module.Finite.equiv pres.symm.toLinearEquiv
  let etT : Algebra.Etale S T := Algebra.Etale.of_equiv pres.symm
  let : IsFinite (B.inclusion.map π) := projection ▸ (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap S T))).mpr
    (RingHom.finite_algebraMap.mpr fin)
  let : Etale (B.inclusion.map π) := projection ▸
    (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr etT)
  refine ⟨finiteEtaleSignedModel q u et r χ B hT π unit two,fun Ω _ _ φ ↦ ?_⟩
  rw [finiteSignedModel_rank q u et r χ B hT π unit two]
  simp only [GeometricPoint.source, projection]
  let : Algebra S Ω := φ.toAlgebra
  rw [Nat.card_congr (Spec.homEquivAlgHom (R:=S) (A:=T) (B:=Ω))]
  exact geometricCard ((e.baseChange S).map pres.symm.toLinearEquiv)

end DirectImage

end Algebraic

section Signed

open Stacks.EtaleCohomology FiniteParameterChart EllipticArtinSchreier

variable {k : Type} [Field k] [Fintype k] {p n b d h : ℕ}
variable (I : Ideal (Poly (Alg k) p)) [I.IsPrime]
variable (A : Type) [CommRing A] [Algebra (Poly (Alg k) p ⧸ I) A]
variable (e : Module.Basis (Fin d) (Poly (Alg k) p ⧸ I) A)
variable (c : Fin d → Fin d → Fin d → Poly (Alg k) p)
variable (tableFacts : ∀ i j l, Ideal.Quotient.mk I (c i j l) = e.repr (e i * e j) l)
local notation "Q₀" => Poly (Alg k) p ⧸ I
local notation "D₀" => equation c
local notation "S₀" => Localization.Away (Ideal.Quotient.mk I (equation c))
variable (T : Type) [CommRing T] [Nontrivial T] [Algebra k T]
  [Algebra (Localization.Away (Ideal.Quotient.mk I (equation c))) T]
variable (pres : T ≃ₐ[Localization.Away (Ideal.Quotient.mk I (equation c))]
    Localization.Away (Ideal.Quotient.mk I (equation c)) ⊗[Poly (Alg k) p ⧸ I] A)

include tableFacts pres in
omit [Fintype k] [I.IsPrime] [Nontrivial T] [Algebra k T] in
private theorem chartProperties :
    Module.Finite (S₀) T ∧ Algebra.Etale (S₀) T := by
  obtain ⟨fin,et⟩ := on_principalChart I A e c tableFacts
  exact ⟨Module.Finite.of_basis ((e.baseChange (S₀)).map pres.symm.toLinearEquiv),
    Algebra.Etale.of_equiv (A := (S₀) ⊗[(Q₀)] A) pres.symm⟩

include tableFacts pres in
/-- On the trace-discriminant chart of a bounded multiplication table the
shared stalk ranks are exactly the rank of the algebra in degree zero and
zero in positive degree, for every character. All connected stalk models
on this same chart follow from the corresponding seed field. -/
theorem signedModels (bound : ∀ i j l, (c i j l).totalDegree ≤ h)
    (generic : Algebra.Etale (FractionRing (Q₀)) (FractionRing (Q₀) ⊗[(Q₀)] A))
    {q m : ℕ} (cc : complexity (zeroLocus (Alg k) I) q) (dim : affineDim (zeroLocus (Alg k) I) = m)
    (phase : Phase k p n) (size : phase.bounded b) (odd : ringChar k ≠ 2)
    (r u : T) (unit : IsUnit u)
    (chart : ∀ z : points I (D₀), ∃ v : algebraPoints I (D₀) T z ≃ phase.domain z.val,
      ∀ t, read I (D₀) T z t r = phase.value z.val (v t).val ∧
        read I (D₀) T z t u = phase.unit z.val (v t).val ∧
        ∀ a : k, read I (D₀) T z t (algebraMap k T a) = algebraMap k (Alg k) a)
    (base : EtaleData) (ι : Coeff →+* ℂ) :
    D₀ ∉ I ∧ (D₀).totalDegree ≤ d*(h+h) ∧
    complexity (points I (D₀)) (q+(p+(d*(h+h)+1)+1)+q*(p+(d*(h+h)+1)+1)) ∧
    dimAtMost (zeroLocus (Alg k) I \ points I (D₀)) ((m:ℤ)-1) ∧
    ∀ (ψ : AddChar k ℂ) (i : ℕ),
      (∀ z : points I (D₀), (base.withGeometricRanks ι).rank phase ψ z.val i = if i = 0 then d else 0) ∧
      ((base.withGeometricRanks ι).lisse phase ψ i (points I (D₀)) →
        Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ i (points I (D₀)))) := by
  have nz := equation_notMem I A e c tableFacts generic
  have deg := equation_degree c bound
  obtain ⟨fin,et⟩ := chartProperties I A e c tableFacts T pres
  let π := Spec.algebraMap (S₀) T
  let : IsFinite π := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap (S₀) T))).mpr
    (RingHom.finite_algebraMap.mpr fin)
  let : Etale π := (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr et)
  have F (z : points I (D₀)) : (phase.domain z.val).Finite := by
    let y : GeometricPoint (Spec (.of (S₀))) := ⟨Alg k,Spec.map (CommRingCat.ofHom (evaluation I (D₀) z))⟩
    let : Algebra (S₀) (Alg k) := (evaluation I (D₀) z).toAlgebra
    let := finite_geometricPointLifts π y
    have : Finite (phase.domain z.val) := Finite.of_equiv _ ((Spec.homEquivAlgHom (R:=(S₀)) (A:=T) (B:=Alg k)).trans
      (chart z).choose)
    exact Set.toFinite _
  refine ⟨nz,deg,points_complexity I (D₀) cc deg,points_dimension I (D₀) dim nz,fun ψ i ↦ ?_⟩
  cases i with
  | zero =>
    refine ⟨fun z ↦ ?_,?_⟩
    · rw [geometricRanks_finiteFibre_zero base ι phase size z.val (F z) odd ψ]
      simp only [ite_true]
      change Nat.card (phase.domain z.val) = d
      rw [← Nat.card_congr (chart z).choose]
      let : Algebra (S₀) (Alg k) := (evaluation I (D₀) z).toAlgebra
      exact geometricCard (Ω:=Alg k) ((e.baseChange (S₀)).map pres.symm.toLinearEquiv)
    · let : UniversalHomeomorphism (𝟙 (Spec (.of T))) := universalHomeomorphism_of_isIso _
      exact signedStalkModel I (D₀) T nz (𝟙 _) π (by simp [π]) phase size odd r u unit chart base ι ψ
  | succ i =>
    refine ⟨fun z ↦ ?_,positiveStalkModel I (D₀) nz phase size odd F i base ι ψ⟩
    simpa using geometricRanks_finiteFibre_positive base ι phase size z.val (F z) odd ψ i

end Signed

end DimensionGrowth.Fourier.FiniteTable
