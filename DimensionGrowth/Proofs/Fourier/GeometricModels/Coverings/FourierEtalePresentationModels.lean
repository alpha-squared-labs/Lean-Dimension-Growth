/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierEtalePresentationCut
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteEtaleAdicShriek

/-! Simultaneous ordinary adic and geometric stalk models on the bounded
principal chart of a fixed étale presentation. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FiniteParameterChart Stacks.EtaleCohomology
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Models
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (I : Ideal (Poly (Alg k) p)) [I.IsPrime]
    (D : Poly (Alg k) p) (nz : D ∉ I)
local notation "S₀" => Localization.Away (Ideal.Quotient.mk I D)
variable (A : Type) [CommRing A] [Nontrivial A] [Algebra (Localization.Away (Ideal.Quotient.mk I D)) A] [Algebra k A]
local notation "f₀" => Spec.algebraMap (S₀) A

include nz in
/-- On a finite étale affine chart, the degree-zero stalk model is the
actual signed direct image. The geometric ranks in every positive degree
vanish for the same chart. -/
theorem finiteEtaleChart_stalkModels [IsFinite (f₀)] [Etale (f₀)]
    (phase : Phase k p n) (size : phase.bounded b) (odd : ringChar k ≠ 2)
    (r u : A) (unit : IsUnit u)
    (chart : ∀ z : points I D, ∃ e : algebraPoints I D A z ≃ phase.domain z.val,
      ∀ t, read I D A z t r = phase.value z.val (e t).val ∧ read I D A z t u = phase.unit z.val (e t).val ∧
        ∀ a : k, read I D A z t (algebraMap k A a) = algebraMap k (Alg k) a)
    (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
    (seed : (base.withGeometricRanks ι).lisse phase ψ i (points I D)) :
    Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ i (points I D)) := by
  cases i with
  | zero =>
    let : UniversalHomeomorphism (𝟙 (Spec (.of A))) := universalHomeomorphism_of_isIso _
    exact signedStalkModel I D A nz (𝟙 _) (f₀) (Category.id_comp _).symm phase size odd r u unit chart base ι ψ seed
  | succ i =>
    apply positiveStalkModel I D nz phase size odd _ i base ι ψ seed
    intro z
    let y : GeometricPoint (Spec (.of (S₀))) := ⟨Alg k,Spec.map (CommRingCat.ofHom (evaluation I D z))⟩
    let : Algebra (S₀) (Alg k) := (evaluation I D z).toAlgebra
    let := finite_geometricPointLifts (f₀) y
    have : Finite (phase.domain z.val) := Finite.of_equiv _ ((Spec.homEquivAlgHom (R:=(S₀)) (A:=A) (B:=Alg k)).trans (chart z).choose)
    exact Set.toFinite _
end Models

section Integral
variable {R : Type} [CommRing R] {m : ℕ} {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of R)) [Etale f] (gens : Fin m → R) (generates : Function.Surjective (aeval (R:=ℤ) gens))

include generates
/-- Degree and complexity are bounded before the characteristic and the
phase are chosen. The equation supplies the original generic stalk-model
conclusion whenever the signed phase chart is a cartesian specialization
of this étale presentation and the shared lissity predicate holds. -/
theorem etalePresentation_genericModels (b c : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (phase : Phase k p n),
      phase.bounded b → ringChar k ≠ 2 → ∀ (I : Ideal (Poly (Alg k) p)) [I.IsPrime],
      complexity (zeroLocus (Alg k) I) c → ∀ e : ℕ, affineDim (zeroLocus (Alg k) I) = e →
      ∀ (θ : R →+* (Poly (Alg k) p ⧸ I)) (z : Fin m → Poly (Alg k) p),
        (∀ j, Ideal.Quotient.mk I (z j) = θ (gens j)) → (∀ j, (z j).totalDegree ≤ b) →
      ∃ D : Poly (Alg k) p, D ∉ I ∧ D.totalDegree ≤ N ∧ complexity (points I D) N ∧
        dimAtMost (zeroLocus (Alg k) I \ points I D) ((e:ℤ)-1) ∧
        ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra (Localization.Away (Ideal.Quotient.mk I D)) A]
          [Algebra k A] (a : Spec (.of A) ⟶ X),
          IsPullback (Spec.algebraMap (Localization.Away (Ideal.Quotient.mk I D)) A) a (etaleComponentMap I θ D) f →
          ∀ r u : A, IsUnit u → (∀ z : points I D, ∃ v : algebraPoints I D A z ≃ phase.domain z.val,
            ∀ t, read I D A z t r = phase.value z.val (v t).val ∧ read I D A z t u = phase.unit z.val (v t).val ∧
              ∀ j : k, read I D A z t (algebraMap k A j) = algebraMap k (Alg k) j) →
          ∀ (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
            (base.withGeometricRanks ι).lisse phase ψ i (points I D) →
            Nonempty (LisseStalkModel (base.withGeometricRanks ι) phase ψ i (points I D)) := by
  obtain ⟨N,on⟩ := etalePresentation_affineCut f gens generates b
  let h := b+(N+1)+1
  refine ⟨max N (c+h+c*h),fun k _ _ p n phase size odd I _ cc e dim θ z lifts cap ↦ ?_⟩
  obtain ⟨D,nz,degree,finite⟩ := on (Alg k) p I θ z lifts cap
  have arity := size.1.1
  have le : p+(N+1)+1 ≤ h := by dsimp [h]; omega
  refine ⟨D,nz,degree.trans (le_max_left ..),(points_complexity I D cc degree).enlarge
    ((Nat.add_le_add (Nat.add_le_add_left le c) (Nat.mul_le_mul_left c le)).trans (le_max_right ..)),
    points_dimension I D dim nz,?_⟩
  intro A _ _ _ _ a square r u unit chart base ι ψ i seed
  obtain ⟨fin,et⟩ := finite _ a square
  exact finiteEtaleChart_stalkModels I D nz A phase size odd r u unit chart base ι ψ i seed

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify

local instance etaleCut_targetNoetherian {K : Type} [Field K] {p : ℕ} (I : Ideal (Poly K p))
    (D : Poly K p) (B : BigEtaleSite.{0}) (h : B.Contains (Spec (.of (Localization.Away (Ideal.Quotient.mk I D))))) :
    IsNoetherian (B.obj _ h).obj := inferInstanceAs (IsNoetherian (Spec (.of (Localization.Away (Ideal.Quotient.mk I D)))))

/-- On the same type of bounded chart, *every* lisse dyadic coefficient
on the specialized source has lisse ordinary compact direct images in
all degrees. The coefficient can vary freely between specializations. -/
theorem etalePresentation_adicShriek (b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (I : Ideal (Poly K p)) [I.IsPrime]
      (θ : R →+* (Poly K p ⧸ I)) (z : Fin m → Poly K p),
      (∀ j, Ideal.Quotient.mk I (z j) = θ (gens j)) → (∀ j, (z j).totalDegree ≤ b) →
      ∃ D : Poly K p, D ∉ I ∧ D.totalDegree ≤ N ∧ ∀ (B : BigEtaleSite.{0})
        (T : B.Scheme) [IsNoetherian T.obj] (h : B.Contains (Spec (.of (Localization.Away (Ideal.Quotient.mk I D)))))
        (v : T ⟶ B.obj _ h) (a : T.obj ⟶ X), IsPullback (B.inclusion.map v) a (etaleComponentMap I θ D) f →
        ∀ (compact : CompactificationOf (Over.mk (B.inclusion.map v))) (G : LAdicSheaf.{0,1} B T 2),
          G.IsLisse → ∀ i, (LAdicSheaf.higherDirectImageShriek B 2 v compact G i).IsLisse := by
  obtain ⟨N,on⟩ := etalePresentation_affineCut f gens generates b
  refine ⟨N,fun K _ p I _ θ z lifts cap ↦ ?_⟩
  obtain ⟨D,nz,degree,finite⟩ := on K p I θ z lifts cap
  refine ⟨D,nz,degree,?_⟩
  intro B T _ h v a square compact G loc i
  obtain ⟨fin,et⟩ := finite _ a square
  exact finiteEtale_adicShriek_isLisse B v compact G loc i

end Integral
end DimensionGrowth.Fourier
