/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreMonodromy
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierRepresentedCurveTop
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusCompactTwo

/-! On a geometric curve a negative signed character annihilates twice the
actual compact second cohomology, even at dyadic coefficient precisions. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.RegularTernaryCentre
open BettiPhaseGraph ArtinSchreierTwist EtaleLinearHom EtaleCompactSections KummerSign MonoidalCategory
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify ArtinSchreierTwist.sliceLocallyBijective Sheaf.monoidalCategory
local instance (S : Type) [Ring S] (Y : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} S Y) :=
  etaleModules_enoughInjectives.{0,0} S Y

variable {k A R S : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [CommRing S] [Fintype S]
    (q : R →+* S) (u : A) (hu : IsUnit u) (two : IsUnit (2 : A)) (et : Algebra.Etale A (KummerSign.Cover u))
    (r : A) (χ : AddChar k S)
local notation "U" => Spec (.of A)
local notation "L" => (extendCoeff (U) q).obj (KummerSign.signSheaf u et R)
local notation "T" => ArtinSchreierTwist.characterSheaf r (finiteEtale_fibre k A r).1 χ ⊗ (L)

/-- For any finitely punctured smooth proper curve, a negative value of
the signed character gives two-torsion on the compact H² of the tensor of
the additive sheaf and the reduced Kummer line. -/
theorem signedCurve_compactTwo_annihilated [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    (z : GeometricPoint (U)) (negative : ∃ g, signedFiniteCharacter u hu two r χ z g = -1)
    {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [Smooth c] (dim : topologicalKrullDim C = 1)
    (j : (U) ⟶ C) [IsOpenImmersion j] (fin : ((Set.range j.base)ᶜ).Finite)
    (hn : IsUnit ((Fintype.card S : ℕ) : K)) :
    ∀ w : (fourierCompactModuleFunctor j S 2).obj (T), (2 : ℕ) • w = 0 := by
  classical
  let B := BigEtaleSite.ofSet ({(U)} : Set Scheme.{0})
  let h := BigEtaleSite.contains_ofSet ({(U)} : Set Scheme.{0}) (Set.mem_singleton (U))
  let V := B.obj (U) h
  let χ₀ := signedFiniteCharacter u hu two r χ z
  let N := characterContinuousModule S χ₀ (signedFiniteCharacter_openKer u hu two r χ z)
  let σ := finiteTypeContinuousModuleRepresentation S _ N
  obtain ⟨g,hg⟩ := negative
  have kill (v : Stacks.Trace.coinvariants σ) : (2 : ℕ) • v = 0 := by
    obtain ⟨w,rfl⟩ := (Submodule.mkQ_surjective _) v
    let p := Stacks.Trace.coinvariantsMk σ
    have e := Stacks.Trace.coinvariantsMk_group_action σ g w
    change p ((χ₀ g : S) • w) = p w at e
    rw [show χ₀ g = -1 from hg,Units.val_neg,Units.val_one,neg_one_smul,map_neg] at e
    change (2 : ℕ) • p w = 0
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact e
  obtain ⟨identify⟩ := signedTensorSheafIso q u hu two et r χ z B h
  let G := SmallEtale.topology B V.obj V.property
  let H := sheafCompose G (ModuleCat.uliftFunctor.{0,1} S)
  let undo (F : Sheaf G (ModuleCat.{1} S)) : H.obj F ≅ F := ObjectProperty.isoMk _
    (NatIso.ofComponents (fun W ↦ (ULift.moduleEquiv.{0} (R := S) (M := F.obj.obj W)).toModuleIso) (fun _ ↦ rfl))
  let cmp : (lisseEtaleSheaf B V z S).obj N ≅ (representationSheaf B V z S).obj N :=
    (SmallEtale.sheafEquiv B V.obj V.property (ModuleCat.{1} S)).functor.mapIso (undo _).symm
  let D := etaleModuleGlobalSections.{0,0} S C
  let J := etaleModuleExtensionByZero.{0,0} S j
  let : NeZero ((Fintype.card S : ℕ) : K) := ⟨hn.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Fintype.card S)
  let top := Fourier.representedCompactTwoCoinvariants c dim S B V z hn hζ j fin N
  let same := (Fourier.compactCurveDirectImageEquiv j S (T) 2).trans
    (((Stacks.DerivedIndexing.rightDerivedIso D 2).app (J.obj _) ≪≫
      (D.rightDerivedPlus (2:ℤ)).mapIso (J.mapIso (identify ≪≫ cmp))).toLinearEquiv.toAddEquiv.trans top.toAddEquiv)
  intro w
  apply same.injective
  rw [map_nsmul,map_zero]
  exact kill _

end DimensionGrowth.RegularTernaryCentre
