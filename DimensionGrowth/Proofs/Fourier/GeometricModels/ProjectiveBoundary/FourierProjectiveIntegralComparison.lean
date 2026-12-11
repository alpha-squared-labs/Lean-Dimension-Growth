/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactLineBoundary
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierReciprocalProjectivePhase
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineFiniteType

/-! The canonical comparison for the polynomial one-dimensional Fourier
integral on the projective line over the full frequency line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] {D : Type} [CommRing D] [Algebra k D] [IsDomain D] [IsIntegrallyClosed D]
local notation "Base" F:arg => Polynomial F
local notation "ξ" F:arg => (Polynomial.X : Polynomial F)
local notation "R" F:arg => Polynomial (Polynomial F)
local notation "y" F:arg => (Polynomial.X : Polynomial (Polynomial F))
local notation "r" F:arg => algebraMap (Base F) (R F) (ξ F)
local notation "Puncture" F:arg => Localization.Away (ξ F)
local notation "W" F:arg => Localization.Away (r F)
local notation "V" F:arg d:arg => Localization.Away (algebraMap (Base F) (Localization.Away d) (ξ F))
local notation "Cov" E:arg F:arg => AdjoinRoot (infinityFinitePolynomial (Fintype.card E) (ξ F) (-1 : (Polynomial F)ˣ))
local notation "c" E:arg F:arg => algebraMap (Base F) (Cov E F) (ξ F)
local notation "Vup" E:arg F:arg d:arg => Localization.Away (algebraMap (Cov E F) (Localization.Away d) (c E F))
local notation "uu" F:arg => IsLocalization.Away.map (Puncture F) (W F) (algebraMap (Base F) (R F)) (ξ F)
local notation "α" F:arg => (uu F) (IsLocalization.Away.invSelf (S := Puncture F) (ξ F)) *
  algebraMap (R F) (W F) (y F)
attribute [local instance] frequencyPlane_domain
local instance (T : Type) [CommRing T] [IsDomain T] : ConnectedSpace (Spec (.of T)) := inferInstance

/-- The affine input chart in the projective line over the frequency line. -/
@[expose] def frequencyProjective_compactification (D : Type) [CommRing D] :
    CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : (Base D) →+* (R D))))) := by
  let pr := (projectiveLine (Base D) ↘ Spec (.of (Base D)))
  exact ⟨StructuredArrow.mk (Y := Over.mk pr) (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : (Base D) →+* (R D))))) (projectiveLineXChart (Base D)) (projectiveLineXChart_comp_structureMorphism (Base D))),
    inferInstanceAs (IsOpenImmersion (projectiveLineXChart (Base D))),projectiveLine_isProper_inst (Base D)⟩

variable (p e : ℕ) [Fact p.Prime] [CharP k p] (size : Fintype.card k = p^e)
  (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
  (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (Base D)))))
  (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : k)) (van : (N : Λ) = 0)
  (site : BigEtaleSite.{0}) (sa : schemeSizeBelow site.cutoff (Spec (.of (W D))))
  (sn : schemeSizeBelow site.cutoff (Spec (.of (V D (y D)))))
  (sz : schemeSizeBelow site.cutoff (Spec (.of (V D ((y D)+1)))))
  (su : schemeSizeBelow site.cutoff (Spec (.of (Vup k D ((Polynomial.X : Polynomial (Cov k D))+1)))))
  (sv : schemeSizeBelow site.cutoff (Spec (.of (Vup k D (Polynomial.X : Polynomial (Cov k D))))))
  (za : GeometricPoint (Spec (.of (W D))))
  (sB : schemeSizeBelow site.cutoff (Spec (.of (R D)))) (zB : GeometricPoint (Spec (.of (R D))))
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "h" => Spec.map (CommRingCat.ofHom (uu D))
local notation "j" => Spec.algebraMap (R D) (W D)
local notation "L" o:arg => artinSchreierLevelSheaf k (W D) (α D) Λ ψ site sa za o

local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : D →+* (Base D))))
local notation "u₀" => Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap D (Puncture D))
  (IsLocalization.Away.invSelf (S := Puncture D) (ξ D))))
local notation "g" => (y D) * Polynomial.C (ξ D)
local notation "N₀" q:arg => artinSchreierLevelSheaf k (R D) (g) Λ ψ site sB zB q
local notation "ex₀" q:arg => frequencyShift_exact k Λ ψ site sB zB (g) q
local notation "G" q:arg => (etaleModuleDerivedTensorRight Λ (N₀ q) (ex₀ q)).obj
  ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (π)).obj K)
local notation "Z" => frequencyPlane_infinity D
local notation "xC" => projectiveLineXChart (Base D)
local notation "yC" => projectiveLineYChart (Base D)
local notation "b" => (frequencyPlane_chartSwap D).hom ≫ (yC)
local notation "s∞" => Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Base D))) ≫ (yC)
local notation "v" => frequencyPlane_toFinite D
local notation "Rpf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "T" A:arg => etaleDerivedTensor.{0,0} Λ (Spec (.of A))
local notation "single" A:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of A))) 0

include size order sum pos unit van sa sn sz su sv za in
/-- The ordinary derived extension of the exact polynomial Fourier integrand
to the projective line over the frequency line vanishes on its infinity section. -/
theorem frequencyProjective_infinityZero (q : (finiteEtaleFiberFunctor zB).obj (cover k (R D) (g))) :
    IsZero ((pb (s∞)).obj ((Rpf (xC)).obj (G q).obj)) := by
  obtain ⟨o⟩ := nonempty_finiteEtaleFiber_cover k (α D) za
  let K' := (etaleModuleDerivedInverseImagePlus.{0,0} Λ (u₀)).obj K
  obtain ⟨l,lo⟩ := K'.property
  have zero := frequencyPlane_infinityZero k p e size Λ ψ order sum K'.obj l lo N pos unit van site sa sn sz su sv za o
  let φ := (frequencyPlane_finiteAlg D).restrictScalars k
  have e := (frequencyPhasePullback Λ ψ site sB sa zB za φ (g) (α D) (frequencyPlane_finitePhase D) q o).some
  change (etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom (frequencyPlane_finiteAlg D).toRingHom))).obj _ ≅ _ at e
  rw [frequencyPlane_finiteAlg_spec] at e
  have fac : (v) ≫ (π) = (h) ≫ (u₀) := by
    rw [← frequencyPlane_finiteAlg_spec,← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (frequencyPlane_finiteInput D)
  let a := (etaleDerived_exactTensorIso Λ _ (N₀ q) (ex₀ q)).app ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (π)).obj K)
  let w := (pb (v)).mapIso a.symm ≪≫ frequencyPhasePullbackTensor Λ (v) (π) ((h) ≫ (u₀)) fac e K.obj ≪≫
    (((T (W D)).obj ((single (W D)).obj (L o)))).mapIso
      ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ (h) (u₀)).app K.obj)
  let sq := frequencyPlane_projectiveSquare D
  have := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion_unconditional.{0,0} Λ (xC) (b) (v) (j) sq
  let bc := asIso ((etaleModuleDerivedBaseChangeGeneral.{0,0} Λ (xC) (b) (v) (j) sq.w).app (G q).obj)
  rw [← frequencyPlane_projectiveSection]
  exact zero.of_iso ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ (Z) (b)).app _ ≪≫
    (pb (Z)).mapIso (bc ≪≫ (Rpf (j)).mapIso w))


include size order sum pos unit van sa sn sz su sv za in
/-- Forgetting supports for the exact Fourier integral with phase xy over
the full frequency line is invertible for this projective compactification. -/
theorem frequencyProjective_compactToStar (q : (finiteEtaleFiberFunctor zB).obj (cover k (R D) (g))) :
    IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ _ (frequencyProjective_compactification D)).app (G q)) := by
  have comp : Set.range (xC).base = (Set.range (s∞).base)ᶜ := range_projectiveLineXChart_eq_compl
  have hi : IsIso ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ (frequencyProjective_compactification D).immersion).app (G q)) := openComparison_of_unboundedBoundary Λ (s∞) (xC) comp (G q)
    (frequencyProjective_infinityZero k p e size Λ ψ order sum K N pos unit van site sa sn sz su sv za sB zB q)
  change IsIso ((etaleModuleDerivedDirectImage.{0,0} Λ _).map _ ≫ (etaleModuleDerivedDirectImageComp _ _ _ _ _).inv.app _)
  infer_instance

local notation "pr" => Spec.map (CommRingCat.ofHom (Polynomial.C : (Base D) →+* (R D)))

include size order sum pos unit van sa sn sz su sv za in
/-- For the projection of the affine plane to its frequency coordinate, the
same canonical map is invertible with any chosen compactification. -/
theorem frequencyProjective_compactToStar_any (cpt : CompactificationOf (Over.mk (pr)))
    (q : (finiteEtaleFiberFunctor zB).obj (cover k (R D) (g))) :
    IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ (pr) cpt).app (G q)) := by
  have : LocallyOfFiniteType (pr) := inferInstanceAs
    (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (Base D) (R D)))))
  have iso := frequencyProjective_compactToStar k p e size Λ ψ order sum K N pos unit van site sa sn sz su sv za sB zB q
  let j₀ := frequencyProjective_compactification D
  let obj : (isTorsionPlus.{0,0} Λ _).FullSubcategory := ⟨G q, isTorsionPlus_of_finite Λ _ _⟩
  have eq := NatTrans.congr_app (derivedLowerShriekCompactificationIsoUniv_hom_comp_toDirectImage
    Λ cpt j₀) obj
  change (derivedLowerShriekCompactificationIsoUniv (pr) cpt j₀ Λ).hom.app obj ≫
    (derivedLowerShriekToDirectImage.{0,0} Λ (pr) j₀).app (G q) =
    (derivedLowerShriekToDirectImage.{0,0} Λ (pr) cpt).app (G q) at eq
  rw [← eq]
  infer_instance

local notation "mφ" => (Polynomial.aeval (g) : (Base k) →ₐ[k] (R D))
local notation "μ" => Spec.map (CommRingCat.ofHom (mφ).toRingHom)
local notation "Lμ" t:arg => (etaleModuleInverseImage.{0,0} Λ (μ)).obj (affineLineArtinSchreierSheaf k Λ ψ site t)

omit [IsDomain D] [IsIntegrallyClosed D] in
/-- The multiplication pullback of the universal phase has exact tensor. -/
theorem frequencyProjective_pairingExact (t : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Base k) (ξ k))) :
    IsExactTensorRight Λ (Lμ t) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ site t))

include size order sum pos unit van sa sn sz su sv za sB zB in
/-- For the kernel pulled back from the universal Artin–Schreier line by
multiplication xy, forgetting supports is invertible on every bounded-below
input, for any compactification of the projection to the frequency. -/
theorem frequencyProjective_pairingCompactToStar (cpt : CompactificationOf (Over.mk (pr)))
    (t : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Base k) (ξ k))) :
    IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ (pr) cpt).app
      ((etaleModuleDerivedTensorRight Λ (Lμ t) (frequencyProjective_pairingExact (D := D) k Λ ψ site t)).obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (π)).obj K))) := by
  obtain ⟨q⟩ := nonempty_finiteEtaleFiber_cover k (g) zB
  have phase := (frequencyPhasePullback Λ ψ site (schemeSizeBelow_spec_polynomial k site) sB
    (affineLineOrigin k) zB (mφ) (ξ k) (g) (Polynomial.aeval_X _) t q).some
  let eq := (etaleModuleDerivedTensorRightIsoOfIso Λ phase (frequencyProjective_pairingExact (D := D) k Λ ψ site t) (ex₀ q)).app
    ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (π)).obj K)
  exact (NatTrans.isIso_app_iff_of_iso _ eq).2
    (frequencyProjective_compactToStar_any k p e size Λ ψ order sum K N pos unit van site sa sn sz su sv za sB zB cpt q)

end DimensionGrowth.Fourier
