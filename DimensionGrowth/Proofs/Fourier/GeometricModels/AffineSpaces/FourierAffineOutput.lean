/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreSpecialization

/-! Fourier evaluation of a compact direct image along a polynomial output
map. The fibre integral is computed on the original source with the sum
of its phase and the linear combination of its output coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "phase" s:arg => affineFourierPhase k Λ ψ B o s
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i
section Push
variable {A S : Type} [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]
    (h : A →ₐ[k] S) (j : CompactificationOf (Over.mk (sp h)))

/-- Exact Fourier twisting of a compact direct image pulls the phase back
to the source and adds it to the existing phase. -/
def affineOutput_twist (s : A) (t : S)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of S)))) :
    (T s).obj ((Cpt (sp h) j).obj ((T t).obj K)) ≅ (Cpt (sp h) j).obj ((T (t + h s)).obj K) := by
  have free : IsLocallyFreeEtaleModule Λ (phase s) :=
    isLocallyFreeEtaleModule_inverseImage Λ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  let hp := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (sp h) free)
  let proj := (isoOfIsTorsionPlusι ((derivedLowerShriekProjectionFormula Λ) (sp h) j (phase s) free
    (affineFourierPhase_exact k Λ ψ B o s) hp).some).app ((T t).obj K)
  let pull := (etaleModuleDerivedTensorRightIsoOfIso Λ (affineFourierPhase_pullback k Λ ψ B o h s) hp
    (affineFourierPhase_exact k Λ ψ B o (h s))).app ((T t).obj K)
  exact proj.symm ≪≫ (Cpt (sp h) j).mapIso (pull ≪≫ (affineFourierTwist_add k Λ ψ B o t (h s)).app K)
end Push

variable {Ω S : Type} [Field Ω] [Algebra k Ω] [CommRing S] [Algebra Ω S] [Algebra k S] [IsScalarTower k Ω S]
    {m : ℕ} (D : Fin m → S)
local notation "V" => MvPolynomial (Fin m) Ω
local notation "out" => (MvPolynomial.aeval D : (V) →ₐ[Ω] S).restrictScalars k
local notation "h" => sp (out)
local notation "π" => fourierVectorBase Ω m
omit [Fintype k] in
/-- The composite of the polynomial output and the vector projection is
the structure morphism of the original affine source. -/
theorem affineOutput_over : (h) ≫ (π) = Spec.algebraMap Ω S := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (fun c => (MvPolynomial.aeval D : (V) →ₐ[Ω] S).commutes c))

variable [Algebra.FiniteType Ω S]
    (jh : CompactificationOf (Over.mk (sp ((MvPolynomial.aeval D : MvPolynomial (Fin m) Ω →ₐ[Ω] S).restrictScalars k))))
    (j : CompactificationOf (Over.mk (blockProjection Ω m)))
    (js : CompactificationOf (Over.mk (Spec.algebraMap Ω S)))
local notation "F" => relativeVectorTransform k Ω m Λ ψ B o j
local notation "point" w:arg => sp (MvPolynomial.aeval w : (V) →ₐ[Ω] Ω)

omit [Fintype k] [Algebra.FiniteType Ω S] in
/-- Evaluation of the frequency form along the output coordinates. -/
theorem affineOutput_linearForm (w : Fin m → Ω) :
    (out) (frequencyLinearForm w) = ∑ i, D i * algebraMap Ω S (w i) := by
  change (MvPolynomial.aeval D : (V) →ₐ[Ω] S) (frequencyLinearForm w) = _
  simp [frequencyLinearForm]

/-- The normalized stalk of the compactly pushed input equals compact
cohomology of the original source with its full polynomial phase. The
remaining coefficient complex can in particular carry a Kummer twist. -/
def affineOutput_stalk [IsSepClosed Ω] (w : Fin m → Ω) (t : S)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of S)))) (i : ℤ) :
    (etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))).obj ((I (point w)).obj
      ((H i).obj ((F).obj ((Cpt (h) jh).obj ((T t).obj K))))) ≅
    (H ((m:ℤ)+i)).obj ((compactlySupportedCohomology.{0,0} Ω (Spec.algebraMap Ω S) js Λ).obj
      ((T (t + ∑ a, D a * algebraMap Ω S (w a))).obj K)) := by
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (π) := quasiCompact_of_compactSpace _
  let jc : CompactificationOf (Over.mk (π)) := IsCofiltered.nonempty.some
  let M := (Cpt (h) jh).obj ((T t).obj K)
  let s := frequencyLinearForm w
  let N := (T (t + (out) s)).obj K
  have : LocallyOfFiniteType ((h) ≫ (π)) := (affineOutput_over k (Ω := Ω) D).symm ▸
    (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap Ω S)))
  have : LocallyOfFiniteType (h) := locallyOfFiniteType_of_comp (h) (π)
  have comp (f : Spec (.of S) ⟶ Spec (.of Ω)) (hf : f = (h) ≫ (π)) (c : CompactificationOf (Over.mk f)) :
      (Cpt (π) jc).obj ((Cpt (h) jh).obj N) ≅ (Cpt f c).obj N := by
    subst f
    exact ((isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ (h) (π) jh jc c)).app N).symm
  let e := (Cpt (π) jc).mapIso (affineOutput_twist k Λ ψ B o (out) jh s t K) ≪≫
    comp _ (affineOutput_over k (Ω := Ω) D).symm js
  let phaseEq := congrArg (fun u : S => (T (t+u)).obj K) (affineOutput_linearForm k D w)
  exact relativeFrequency_stalk k Ω m Λ ψ B o j jc w M i ≪≫
    (H ((m:ℤ)+i)).mapIso ((etaleModuleDerivedGlobalSections.{0,0} Λ _).mapIso (e ≪≫ (Cpt (Spec.algebraMap Ω S) js).mapIso (eqToIso phaseEq)))

end DimensionGrowth.Fourier
