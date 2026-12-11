/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreSpecialization
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockClean
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelUpperSupport
import Mathlib.Algebra.AlgebraicCard

/-! The relative Fourier transform on the parameter field itself satisfies
the signed upper support bound, including for inputs defined only there. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω] (m : ℕ)
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "V" => Spec (.of (MvPolynomial (Fin m) Ω))
local notation "π" => fourierVectorBase Ω m
local notation "a" => Spec.map (CommRingCat.ofHom (blockInput k Ω m).toRingHom)
local notation "b" => blockProjection Ω m
local notation "L" => affineFourierPhase k Λ ψ B o (blockPair Ω m)
local notation "G" => blockIntegrand k Ω m Λ ψ B o
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "pbDerived" => etaleModuleDerivedInverseImagePlus.{0,0} Λ (a)
local notation "I" => etaleModuleInverseImage.{0,0} Λ (a)
local notation "U" X:arg => etaleModuleForgetAb.{0,0} Λ X
local notation "D" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))

/-- The specialized integrand uses inverse image and tensor by the pulled
back character on each ordinary cohomology sheaf in the same degree. -/
def blockIntegrand_homology (M : D) (i : ℤ) :
    (I).obj ((H i).obj M) ⊗ (L) ≅ (H i).obj ((G).obj M) := by
  let T := tensorRight (L)
  let h := affineFourierPhase_exact k Λ ψ B o (blockPair Ω m)
  have := h.1
  have := h.2.1
  have := h.2.2
  exact T.mapIso (etaleModuleInverseImageHomologyIso Λ (a) M i) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso T i).app ((pbDerived).obj M)).symm ≪≫
    (H i).mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso T).app ((pbDerived).obj M)).symm

omit [Fintype k] in
private theorem source_square : IsPullback (a) (b) (π) (π) := blockVector_square Ω m

/-- The dimension of the relative source projection bounds the increase in
signed support after pullback and tensor by the geometric pairing. -/
theorem blockIntegrand_upperSupport (M : D) (t : ℤ) (upper : etaleUpperSupport Ω Λ (π) M t) :
    etaleUpperSupport Ω Λ ((b) ≫ (π)) ((G).obj M) (t+m) := by
  intro i s n hn high
  let sq := source_square k Ω m
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (a) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq.flip inferInstance
  have dim : topologicalKrullDim (V) ≤ m := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin m) Ω)) ≤ m
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  have fib := EventualFibreDimension.fiber_dimension_le_of_isPullback _ _ (π) (π) sq.flip m
    (fun y ↦ (((π).fiberι y).isEmbedding.isInducing.topologicalKrullDim_le).trans dim)
  let y := (a) (s.hom default)
  let : Algebra Ω ((V).residueField y) := ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (π).appTop ≫ (V).Γevaluation y).hom.toAlgebra
  have := residueField_finTrdeg Ω (π) y
  obtain ⟨u,hu⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 Ω ((V).residueField y))
  change residueTrdeg Ω (π) y = u at hu
  rw [← sq.w] at hn
  have h := hn.trans (residueTrdeg_le_of_fibreDim Ω (π) (a) m fib (s.hom default))
  change (n:Cardinal) ≤ residueTrdeg Ω (π) y + m at h
  rw [hu] at h
  have num : n ≤ u+m := by exact_mod_cast h
  have hn' : (n-m:ℕ) ≤ residueTrdeg Ω (π) y := by rw [hu]; exact_mod_cast (show n-m ≤ u by omega)
  have z := upper i (s.map (a)) (n-m) hn' (by omega)
  let N := (H i).obj M
  let T := (U _) ⋙ smallEtaleStalkAb s.hom
  exact (stalk_tensor_zero Λ s ((I).obj N) (L) (stalk_pullback_zero Λ (a) s N z)).of_iso
    (T.mapIso (blockIntegrand_homology k Ω m Λ ψ B o M i)).symm

/-- Over any countable field extension of the finite character field, finite
Fourier integration preserves all upper perverse bounds of bounded inputs. -/
theorem relativeVector_upperSupport [Countable Ω] (unit : IsUnit (Fintype.card k : Λ))
    (sum : ∑ c : k, ψ c = 0) (j : CompactificationOf (Over.mk (b))) (M : D)
    (l t : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h)) (upper : etaleUpperSupport Ω Λ (π) M t) :
    etaleUpperSupport Ω Λ (π) ((relativeVectorTransform k Ω m Λ ψ B o j).obj M) t := by
  let N := (G).obj M
  have ht := (affineFourierPhase_exact k Λ ψ B o (blockPair Ω m)).1
  have z (i : ℤ) (van : IsZero ((H i).obj M)) : IsZero ((H i).obj N) :=
    ((tensorRight (L)).map_isZero ((I).map_isZero van)).of_iso (blockIntegrand_homology k Ω m Λ ψ B o M i).symm
  have ln : N.IsGE l := (DerivedCategory.Plus.isGE_iff ..).mpr fun i q ↦ z i ((DerivedCategory.Plus.isGE_iff ..).mp lo i q)
  have un : N.IsLE (l+h) := (DerivedCategory.Plus.isLE_iff ..).mpr fun i q ↦ z i ((DerivedCategory.Plus.isLE_iff ..).mp hi i q)
  let sq := source_square k Ω m
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (b) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsAffineHom (b) := MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance
  have star := affineDirectImage_upperSupport Ω Λ ((b) ≫ (π)) (π) (b) rfl N l (t+m) h ln un
    (blockIntegrand_upperSupport k Ω m Λ ψ B o M t upper)
  let cmp := (derivedLowerShriekToDirectImage.{0,0} Λ (b) j).app N
  have : IsIso cmp := blockCompactToStar Λ k ψ B o unit sum m Ω j M
  intro i s n hn high
  let T := (U _) ⋙ smallEtaleStalkAb s.hom
  let e := ((H 0).shiftIso (m:ℤ) i ((m:ℤ)+i) rfl).app ((derivedLowerShriek.{0,0} (b) j Λ).obj N)
  exact (star ((m:ℤ)+i) s n hn (by omega)).of_iso (T.mapIso (e ≪≫ (H ((m:ℤ)+i)).mapIso (asIso cmp)))

open BettiPhaseGraph EllipticArtinSchreier

/-- The geometric parameter field of the original finite-field family is
countable. Its normalized transform preserves upper support at each actual
positive binary precision. -/
theorem geometricOrder_upperSupport (ι : Coeff →+* ℂ) (χ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : χ ≠ 1) (r : ℕ)
    (j : CompactificationOf (Over.mk (blockProjection (Alg k) m)))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} (characterOrderLevel ι χ (r+1))
      (Spec (.of (MvPolynomial (Fin m) (Alg k)))))) (l t : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h))
    (upper : etaleUpperSupport (Alg k) _ (fourierVectorBase (Alg k) m) M t) :
    etaleUpperSupport (Alg k) _ (fourierVectorBase (Alg k) m)
      ((relativeVectorTransform k (Alg k) m _ (originalOrderCharacter ι χ r) B o j).obj M) t := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : Countable (Alg k) := Set.countable_univ_iff.mp
    ((Algebraic.countable k (Alg k)).mono (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x))
  let c := Katz.finiteCharacterResidue ι χ
  exact relativeVector_upperSupport k (Alg k) m _ _ B o (originalOrder_cardUnit c odd r)
    (originalOrderCharacter_sum c odd nt r) j M l t h lo hi upper

end DimensionGrowth.Fourier
