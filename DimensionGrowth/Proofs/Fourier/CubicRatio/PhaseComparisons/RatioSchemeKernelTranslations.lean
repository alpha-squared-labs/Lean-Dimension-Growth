/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioGeometricPhaseComparison
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioFiberAutomorphism
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusKernelTranslations
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioPhaseSheafCharacter

/-! The kernel that realizes all phase translations acts trivially on
the pullback of every finite étale cover of the actual parameter torus. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommAlgCat Polynomial
namespace DimensionGrowth
open ArtinSchreierTwist
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem fibreFix_of_iso {C : Type*} [Category* C] (F : C ⥤ Type*) (g : F ≅ F)
    {X Y : C} (i : X ≅ Y) (fix : ∀ w, g.hom.app X w = w) (z : F.obj Y) :
    g.hom.app Y z = z := by
  obtain ⟨v,rfl⟩ := ((F.mapIso i).toEquiv.surjective z)
  exact (NatTrans.naturality_apply g.hom i.hom v).trans (congrArg (F.map i.hom) (fix v))

variable (R S Ω : Type) [CommRing R] [CommRing S] [Field Ω] [IsAlgClosed Ω] [Algebra R S]
    [Algebra R Ω] [Algebra S Ω] [IsScalarTower R S Ω]
    [ConnectedSpace (Spec (.of R))] [ConnectedSpace (Spec (.of S))]
local notation "f" => Spec.algebraMap R S
local notation "x" => ratioAffineSchemePoint S Ω
local notation "e" => ratioAffineSchemeGroup S Ω
local notation "π" => finiteEtale_fiberMap R S Ω
local notation "alg" => (FiniteEtale.baseChange.{0} R S).op
local notation "F" => finiteEtaleFiberFunctor (x)

private def affineBaseChangeCoverIso (V : (FiniteEtale.{0} R)ᵒᵖ) :
    (finiteEtaleSpecPoint S).obj ((alg).obj V) ≅ (finiteEtaleBaseChange (f)).obj ((finiteEtaleSpecPoint R).obj V) :=
  MorphismProperty.Over.isoMk
    ((pullbackSpecIso R S V.unop.obj).symm ≪≫ pullbackSymmetry _ _) (by
      change ((pullbackSpecIso R S V.unop.obj).symm ≪≫ pullbackSymmetry _ _).hom ≫
        pullback.snd (Spec.algebraMap R V.unop.obj) (f) = Spec.algebraMap S (TensorProduct R S V.unop.obj)
      simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,pullbackSymmetry_hom_comp_snd,pullbackSpecIso_inv_fst'])

/-- The two realizations of an affine finite étale cover give the same
kernel test for the morphism from Spec S to Spec R. -/
theorem ratioAffineSchemeKernel (g : EtaleFundamentalGroup (Spec (.of S)) (x))
    (ker : (π) ((e) g) = 1) : etaleFundamentalGroupMap (f) (x) g = 1 := by
  let α := ((Functor.whiskeringLeft _ _ _).obj (alg)).mapAut (FiniteEtale.fiber.{0} S Ω)
  have eq : α ((e) g) = 1 :=
    (FiniteEtale.fiberIsoBaseChangeFiber R Ω S).symm.conjAut.injective (by rw [map_one];exact ker)
  let δ := etaleFundamentalGroupMap (f) (x) g
  have := finiteEtaleSpecPoint_isEquivalence R
  have all (V : (FiniteEtale.{0} R)ᵒᵖ) (w : (F).obj ((finiteEtaleSpecPoint S).obj ((alg).obj V))) :
      g.asIso.hom.app _ w = w := by
    let I := ratioAffineSchemeFiberIso S Ω
    obtain ⟨z,rfl⟩ := (I.app ((alg).obj V)).toEquiv.surjective w
    have fixed : ((e) g).asIso.hom.app ((alg).obj V) z = z := congrArg (fun h : Aut ((alg) ⋙ FiniteEtale.fiber.{0} S Ω) ↦ h.asIso.hom.app V z) eq
    exact (ratioAffineSchemeFiberIso_action S Ω g ((alg).obj V) z).symm.trans (congrArg _ fixed)
  have spec (V : (FiniteEtale.{0} R)ᵒᵖ) (w : finiteEtaleFiber ((x).map (f)) ((finiteEtaleSpecPoint R).obj V)) :
      δ.asIso.hom.app _ w = w := by
    let E := finiteEtaleFiberProjectionEquiv (f) (x) ((finiteEtaleSpecPoint R).obj V)
    obtain ⟨z,rfl⟩ := E.surjective w
    have fix := fibreFix_of_iso (F) g.asIso (affineBaseChangeCoverIso R S V) (all V) z
    exact (etaleFundamentalGroupMap_finiteEtaleFiberProjection (f) (x) _ g z).symm.trans (congrArg E fix)
  apply Aut.ext
  ext V w
  exact fibreFix_of_iso _ δ.asIso ((finiteEtaleSpecPoint R).objObjPreimageIso V)
    (spec ((finiteEtaleSpecPoint R).objPreimage V)) w

section Ratio
variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Algebra k (LaurentPolynomial K)]
    (U κ : K) (c : Bool) [IsDomain (ratioTorusSource U c)]
local notation "R₀" => LaurentPolynomial K
local notation "S₀" => ratioTorusSource U c
local notation "Ω₀" => AlgebraicClosure (FractionRing (S₀))
local notation "X₀" => Spec (.of (S₀))
local notation "y" => ratioAffineSchemePoint (S₀) (Ω₀)
local notation "base" => Spec.algebraMap (R₀) (S₀)
local notation "aρ" => AdjoinRoot.root (Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C (ratioTorusCoefficient U c)))
local notation "r₀" => algebraMap (R₀) (S₀) (LaurentPolynomial.C (-κ)) * (aρ)
local notation "oo" => affinePhaseLift k (Ω₀) (r₀)
local notation "lift₀" => ratioSchemePhaseLift (Ω₀) (r₀) (oo)
local instance : ConnectedSpace (X₀) :=
  let _ : IrreducibleSpace (PrimeSpectrum (S₀)) := PrimeSpectrum.irreducibleSpace
  IrreducibleSpace.connectedSpace (PrimeSpectrum (S₀))

include p in
/-- Every prescribed scalar of the original negative phase is realized by
a geometric element acting trivially on the scheme-theoretic torus group. -/
theorem ratioScheme_kernelPhaseScalars (u : U ≠ 0) (odd : (2:K) ≠ 0) (nz : κ ≠ 0)
    {A : Type} [CommRing A] (ψ : AddChar k A) (a : k) :
    ∃ g : EtaleFundamentalGroup (X₀) (y), etaleFundamentalGroupMap (base) (y) g = 1 ∧
      (Stacks.ArtinSchreier.artinSchreierCharacter k (S₀) (r₀) ψ (y) (lift₀) g : A) = ψ a := by
  let I := ratioAffineSchemeGroup (S₀) (Ω₀)
  obtain ⟨h,hπ,ht⟩ := ratioTorus_kernelTranslations (p:=p) U κ c u odd nz (-a)
  refine ⟨I.symm h,ratioAffineSchemeKernel (R₀) (S₀) (Ω₀) _ (by change finiteEtale_fiberMap (R₀) (S₀) (Ω₀) (I (I.symm h)) = 1;rw [I.apply_symm_apply];exact hπ),?_⟩
  rw [← ratioSchemePhase_character (Ω₀) (r₀) ψ (oo)]
  change (affinePhaseCharacter k (Ω₀) (r₀) (oo) ψ (I (I.symm h)) : A) = ψ a
  rw [I.apply_symm_apply]
  change ψ (-(affinePhaseTranslation k (Ω₀) (r₀) (oo) h).toAdd) = ψ a
  rw [ht]
  simp
end Ratio
end DimensionGrowth
