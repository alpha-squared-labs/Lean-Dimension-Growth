/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineRankCodimension
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteFibres
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierQuasiFiniteOutput
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks

/-! The finite-fibre hypothesis implies the original compact rank codimension
bound on each affine chart carrying the pure additive phase. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m : ℕ} (T : Twists k p n m)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {S : Type} [CommRing S] [Nontrivial S] [Algebra (Alg k) S] [Algebra k S]
    [IsScalarTower k (Alg k) S] [Algebra.FiniteType (Alg k) S] (z : Vec (Alg k) p) (x : Fin n → S)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "K̄" => Alg k
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "χ" => originalOrderCharacter ι ψ 0
local notation "V" => MvPolynomial (Fin m) (Alg k)
local notation "X₀" => Spec (.of S)
local notation "Y₀" => Spec (.of (V))
local notation "g" => fourierVectorBase (K̄) m
local notation "ev" => (MvPolynomial.aeval x : Poly (Alg k) n →ₐ[Alg k] S)
local notation "out" => Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval (T.chartOutput z x) :
  (V) →ₐ[K̄] S).restrictScalars k).toRingHom)
local notation "a₀" => (ev) (T.phasePolynomial z 0)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (Λ) (Y₀)) i

/-- A constructible ordinary sheaf on a finite-fibre chart gives a bounded
constructible compact output after shift by the source dimension bound. -/
theorem chartOutput_shiftedSingle_bounds (fib : T.finiteFibres)
    (inj : Function.Injective (fun a : S →ₐ[K̄] K̄ ↦ a ∘ x)) (inside : ∀ a : S →ₐ[K̄] K̄, a ∘ x ∈ T.domain z)
    (jh : CompactificationOf (Over.mk (out))) (e : ℕ) (dim : topologicalKrullDim (X₀) ≤ e)
    (A : EtaleModules.{0,0} (Λ) (X₀)) (cA : IsConstructibleEtaleModule (Λ) A)
    (E : DerivedCategory.Plus (EtaleModules.{0,0} (Λ) (X₀)))
    (a : E ≅ (DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj A) :
    let M := ((derivedLowerShriek.{0,0} (out) jh (Λ)).obj E)⟦(e:ℤ)⟧
    M.IsGE (-(e:ℤ)) ∧ M.IsLE (-(e:ℤ)+0) ∧ (∀ i, IsConstructibleEtaleModule (Λ) ((H i).obj M)) ∧
      etaleUpperSupport (K̄) (Λ) (g) M 0 := by
  intro M
  let G := derivedLowerShriek.{0,0} (out) jh (Λ)
  let K := (DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj A
  have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (g) := quasiCompact_of_compactSpace _
  have : LocallyOfFiniteType ((out) ≫ (g)) := (affineOutput_over k (Ω := Alg k) (T.chartOutput z x)).symm ▸
    (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (K̄) S)))
  have : LocallyOfFiniteType (out) := locallyOfFiniteType_of_comp (out) (g)
  have : LocallyQuasiFinite (out) := T.chartOutput_quasiFinite z x fib inj inside
  obtain ⟨lo,hi,upper⟩ := quasiFinite_compactSingle_bounds (K̄) (Λ) (g) (out) jh A e dim
  let shift (i : ℤ) : (H i).obj M ≅ (H ((e:ℤ)+i)).obj (G.obj K) :=
    ((H 0).shiftIso (e:ℤ) i ((e:ℤ)+i) rfl).app _ ≪≫ (H ((e:ℤ)+i)).mapIso (G.mapIso a)
  refine ⟨?_,?_,?_,?_⟩
  · exact (DerivedCategory.Plus.isGE_iff ..).mpr fun i hlt ↦
      ((DerivedCategory.Plus.isGE_iff ..).mp lo _ (by omega)).of_iso (shift i)
  · exact (DerivedCategory.Plus.isLE_iff ..).mpr fun i hgt ↦
      ((DerivedCategory.Plus.isLE_iff ..).mp hi _ (by omega)).of_iso (shift i)
  · intro i
    have : LocallyOfFinitePresentation (out) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
    let site := BigEtaleSite.ofSet ({(X₀),(Y₀)} : Set Scheme.{0})
    have hx : site.Contains (X₀) := BigEtaleSite.contains_ofSet _ (by simp)
    have hy : site.Contains (Y₀) := BigEtaleSite.contains_ofSet _ (by simp)
    have : CompactSpace (site.obj _ hy).obj := inferInstanceAs (CompactSpace (Y₀))
    have : QuasiSeparatedSpace (site.obj _ hy).obj := inferInstanceAs (QuasiSeparatedSpace (Y₀))
    have cK := isConstructibleEtaleModule_homology_singleFunctor
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) site hx A).mp cA)
    have co := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible site
      (X := site.obj _ hx) (Y := site.obj _ hy) (out) jh (Λ)).1 K
      (fun q ↦ ⟨cK q,isTorsionEtaleModule_of_finite (Λ) _ _⟩) ((e:ℤ)+i)
    exact (IsConstructibleEtaleModule (Λ)).prop_of_iso (shift i).symm
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) site hy _).mpr co)
  · intro i s n hn hgt
    exact (upper ((e:ℤ)+i) s n hn (by omega)).of_iso
      (((etaleModuleForgetAb (Λ) (Y₀)) ⋙ smallEtaleStalkAb s.hom).mapIso (shift i))

include B o in
/-- For a chart of dimension at most e with distinct points in the
original domain, the finite-fibre assumption alone gives the ordinary
rank bound for its characteristic-zero compact cohomology. -/
theorem chartOutput_finiteFibreCodimension (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (fib : T.finiteFibres) (inj : Function.Injective (fun a : S →ₐ[K̄] K̄ ↦ a ∘ x))
    (inside : ∀ a : S →ₐ[K̄] K̄, a ∘ x ∈ T.domain z)
    (jh : CompactificationOf (Over.mk (out))) (j : CompactificationOf (Over.mk (blockProjection (K̄) m)))
    (C : Vec (Alg k) m → TauCeti.Compactification (Spec.algebraMap (K̄) S)) (e d : ℕ)
    (dim : topologicalKrullDim (X₀) ≤ e) (high : e ≤ d) :
    codimAtLeast {w | compactTowerRank (C w).j (fourierIntegralLevelDiagram (k := k) ((ev) (T.phasePolynomial z w))) ι ψ d ≠ 0}
      (d-e) := by
  let A := affineFourierPhase k (Λ) (χ) B o (a₀)
  let h := affineFourierPhase_exact k (Λ) (χ) B o (a₀)
  have := h.1
  have := h.2.1
  have := h.2.2
  let a := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight A) 0).app (𝟙_ _) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso (λ_ A)
  have free : IsLocallyFreeEtaleModule (Λ) A := isLocallyFreeEtaleModule_inverseImage (Λ) _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k (Λ) (χ) B o)
  obtain ⟨lo,hi,co,upper⟩ := T.chartOutput_shiftedSingle_bounds ι ψ z x fib inj inside jh e dim A
    (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule (Λ) free) _ a
  exact T.chartOutput_rankCodimension_models ι ψ z x B o odd nt jh j C e d high (-(e:ℤ)) 0 lo hi co upper

/-- The affine compact-rank bound with arbitrary fibre compactifications; the
auxiliary Fourier site, origin and relative compactifications are chosen here. -/
theorem chartOutput_compactRankCodimension (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (fib : T.finiteFibres) (inj : Function.Injective (fun a : S →ₐ[K̄] K̄ ↦ a ∘ x))
    (inside : ∀ a : S →ₐ[K̄] K̄, a ∘ x ∈ T.domain z)
    (C : Vec (Alg k) m → TauCeti.Compactification (Spec.algebraMap (K̄) S)) (e d : ℕ)
    (dim : topologicalKrullDim (X₀) ≤ e) (high : e ≤ d) :
    codimAtLeast {w | compactTowerRank (C w).j (fourierIntegralLevelDiagram (k := k) ((ev) (T.phasePolynomial z w))) ι ψ d ≠ 0}
      (d-e) := by
  let h := Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval (R := K̄) (T.chartOutput z x)).restrictScalars k).toRingHom)
  have : LocallyOfFiniteType (h ≫ g) := (affineOutput_over k (Ω := Alg k) (T.chartOutput z x)).symm ▸
    (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (K̄) S)))
  have : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h g
  have : QuasiCompact h := quasiCompact_of_compactSpace _
  have : IsSeparated h := inferInstanceAs (IsSeparated (Spec.map _))
  have : LocallyOfFiniteType g := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (blockProjection (K̄) m) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (blockVector_square (K̄) m) ‹LocallyOfFiniteType g›
  have : QuasiCompact (blockProjection (K̄) m) := quasiCompact_of_compactSpace _
  let jh : CompactificationOf (Over.mk h) := (hasCompactification_of_compactSpace_quasiSeparatedSpace h).choose
  let j : CompactificationOf (Over.mk (blockProjection (K̄) m)) := (hasCompactification_of_compactSpace_quasiSeparatedSpace _).choose
  let site := BigEtaleSite.containing (Spec (.of (Polynomial k)))
  let origin := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  exact T.chartOutput_finiteFibreCodimension ι ψ z x site origin odd nt fib inj inside jh j C e d dim high

end DimensionGrowth.Twists
