/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedResidual
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteFibreRank
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiCoefficientTensorLift
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor

/-! Fourier support on an affine chart with a nonconstant invertible
quadratic weight. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k Ω A : Type} [Field k] [Fintype k] [Field Ω] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra Ω A]
    (Λ : Type) [CommRing Λ] [Finite Λ] (χ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "X₀" => Spec (CommRingCat.of A)
local notation "f" => Spec.algebraMap Ω A
local notation "single" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (X₀)) (0:ℤ)
local notation "lift" => sheafCompose (X₀).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "G" s:arg => ArtinSchreierTwist.characterSheaf s (ArtinSchreierTwist.finiteEtale_fibre k A s).1 χ

/-- Over the finite coefficient ring the derived twist with an arbitrary
small source sheaf computes the lifted compact group of the tensor with
the original affine character. -/
def compactPhase_coefficientComparison (s : A) (C : TauCeti.Compactification (f)) (d : ℕ)
    (N : ModSheaf (X₀) Λ) :
    (compactlySupportedCohomologyGroup.{0,0} Ω (f) (EndpointOrthogonality.stacksCompactification C) Λ d).obj
      ((affineFourierTwist k Λ χ B o s).obj ((single).obj ((lift).obj N))) ≅
    (ModuleCat.uliftFunctor.{1,0} Λ).obj ((fourierCompactModuleFunctor C.j Λ d).obj ((G s) ⊗ N)) := by
  let L := affineFourierPhase k Λ χ B o s
  let Q := compactlySupportedCohomologyGroup.{0,0} Ω (f) (EndpointOrthogonality.stacksCompactification C) Λ d
  let h := affineFourierPhase_exact k Λ χ B o s
  have := h.1
  have := h.2.1
  have := h.2.2
  let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight L) 0).app ((lift).obj N)
  let a := (multiplierPhaseCharacterIso χ B o s (ArtinSchreierTwist.finiteEtale_fibre k A s).1).some
  let sh := presheafToSheaf (X₀).smallEtaleTopology (ModuleCat.{0} Λ)
  let b : (G s) ⊗ N ≅ (tensorCoefficientRight N).obj (G s) :=
    (sheafificationIso (G s) ⊗ᵢ sheafificationIso N) ≪≫ Functor.Monoidal.μIso sh _ _
  let c := (lift).mapIso b ≪≫ (liftedTensorCoefficientRight Λ N).app (G s)
  let tensorIso := (β_ ((lift).obj N) L) ≪≫ (a.symm ⊗ᵢ Iso.refl _) ≪≫ c.symm
  exact Q.mapIso (e ≪≫ (single).mapIso tensorIso) ≪≫
    ((EndpointOrthogonality.compactModuleComparison Λ Ω (f) (EndpointOrthogonality.stacksCompactification C) d).app ((G s) ⊗ N)).symm

end DimensionGrowth.Fourier
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections EtaleLinearHom KummerSign
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {p n m : ℕ} (T : Twists k p n m)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {S : Type} [CommRing S] [Nontrivial S] [Algebra (Alg k) S] [Algebra k S]
    [IsScalarTower k (Alg k) S] [Algebra.FiniteType (Alg k) S] (z : Vec (Alg k) p) (x : Fin n → S)
    (u : S) (et : Algebra.Etale S (Cover u)) (unit : IsUnit u)
local notation "K̄" => Alg k
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "O" => ↥(characterOrder ι ψ)
local notation "ρ" => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1)
local notation "χ" => originalOrderCharacter ι ψ 0
local notation "X₀" => Spec (CommRingCat.of S)
local notation "ev" => (MvPolynomial.aeval x : Poly (Alg k) n →ₐ[Alg k] S)
local notation "out" => Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval (R := K̄) (T.chartOutput z x)).restrictScalars k).toRingHom)
local notation "r" w:arg => (ev) (T.phasePolynomial z w)
local notation "D" w:arg => signedTower (k := k) (r w) u et
local notation "g" => fourierVectorBase (K̄) m

include unit in
/-- All frequencies on the chart have the same first-precision input
line. Under the finite-fibre hypothesis its signed rational rank obeys
the full ordinary codimension bound. -/
theorem chartOutput_signedRankCodimension (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (fib : T.finiteFibres) (inj : Function.Injective (fun a : S →ₐ[K̄] K̄ ↦ a ∘ x))
    (inside : ∀ a : S →ₐ[K̄] K̄, a ∘ x ∈ T.domain z)
    (C : Vec (Alg k) m → TauCeti.Compactification (Spec.algebraMap (K̄) S)) (e d : ℕ)
    (dim : topologicalKrullDim (X₀) ≤ e) (high : e ≤ d) :
    codimAtLeast {w | compactTowerRank (C w).j (D w) ι ψ d ≠ 0} (d-e) := by
  let N := (extendCoeff (X₀) (ρ)).obj (signSheaf u et (O))
  let L := (sheafCompose (X₀).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))).obj N
  let K := (DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj L
  let site := BigEtaleSite.containing (Spec (.of (Polynomial k)))
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  have : LocallyOfFiniteType ((out) ≫ (g)) := (affineOutput_over k (Ω := Alg k) (T.chartOutput z x)).symm ▸
    (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (K̄) S)))
  have : LocallyOfFiniteType (out) := locallyOfFiniteType_of_comp (out) (g)
  have : QuasiCompact (out) := quasiCompact_of_compactSpace _
  have : IsSeparated (out) := inferInstanceAs (IsSeparated (Spec.map _))
  have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (blockProjection (K̄) m) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (blockVector_square (K̄) m) ‹LocallyOfFiniteType (g)›
  have : QuasiCompact (blockProjection (K̄) m) := quasiCompact_of_compactSpace _
  let jh : CompactificationOf (Over.mk (out)) := (hasCompactification_of_compactSpace_quasiSeparatedSpace _).choose
  let j : CompactificationOf (Over.mk (blockProjection (K̄) m)) := (hasCompactification_of_compactSpace_quasiSeparatedSpace _).choose
  let E := (affineFourierTwist k (Λ) (χ) site o (r 0)).obj K
  let M := ((derivedLowerShriek.{0,0} (out) jh (Λ)).obj E)⟦(e:ℤ)⟧
  let A := affineFourierPhase k (Λ) (χ) site o (r 0)
  have := Deligne.geometricTwo_neZero odd
  have two : IsUnit (2:K̄) := isUnit_iff_ne_zero.mpr (NeZero.ne (2:K̄))
  have freeL : IsLocallyFreeEtaleModule (Λ) L := residualSign_locallyFree (ρ) u et K̄ two unit
  have freeA : IsLocallyFreeEtaleModule (Λ) A := isLocallyFreeEtaleModule_inverseImage (Λ) _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k (Λ) (χ) site o)
  let h := affineFourierPhase_exact k (Λ) (χ) site o (r 0)
  have := h.1
  have := h.2.1
  have := h.2.2
  let a := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight A) 0).app L
  obtain ⟨lo,hi,co,upper⟩ := T.chartOutput_shiftedSingle_bounds ι ψ z x fib inj inside jh e dim (L ⊗ A)
    (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule (Λ) (isLocallyFreeEtaleModule_tensor (Λ) freeL freeA)) E a
  let W := {w | compactTowerRank (C w).j (D w) ι ψ d ≠ 0}
  have : Countable (Alg k) := Set.countable_univ_iff.mp
    ((Algebraic.countable k (Alg k)).mono (fun t _ ↦ Algebra.IsAlgebraic.isAlgebraic t))
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := Katz.finiteCharacterResidue ι ψ
  have hit := relativeVector_frequencyDimension k (K̄) m (Λ) (χ) site o j M (originalOrder_cardUnit c odd 0)
    (originalOrderCharacter_sum c odd nt 0) (-(e:ℤ)) 0 0 lo hi upper co ((d:ℤ)-m-e) W
  have bound := hit (fun w live zero ↦ by
    let I := EndpointOrthogonality.stacksCompactification (C w)
    let α := T.chartOutput_fourierStalk z x (Λ) (χ) site o jh j I K w d e
    let β := compactPhase_coefficientComparison (Λ) (χ) site o (r w) (C w) d N
    have vanish := zero.of_iso (α ≪≫ β).symm
    apply compactSignedRank_finiteResidual ι ψ (r w) u et (C w).j d odd K̄ two unit live
    rw [orderTrace_originalCharacter ι ψ 0]
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ((ULift.moduleEquiv (R := (Λ)) (M := (fourierCompactModuleFunctor (C w).j (Λ) d).obj
        (ArtinSchreierTwist.characterSheaf (r w) (ArtinSchreierTwist.finiteEtale_fibre k S _).1 (χ) ⊗ N))).toEquiv.subsingleton_congr.mp (ModuleCat.isZero_iff_subsingleton.mp vanish)))
  rcases bound with empty | ⟨a,degree,cap⟩
  · exact Or.inl empty
  · refine Or.inr ⟨by omega,degree.le.trans ?_⟩
    exact_mod_cast (show a ≤ m-(d-e) by omega)

end DimensionGrowth.Twists
