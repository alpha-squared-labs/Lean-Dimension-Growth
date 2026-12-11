/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerLissity
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedOrderPrecision
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequenceSerre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure

/-! One open at the generic point controls all degrees and all precisions
of the compact image of a filtered integral tower. The residual sheaf
can be any constructible sheaf killed by a positive integer. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

variable (R : Type) [CommRing R] [IsNoetherianRing R] (B : BigEtaleSite.{0}) {X Y : B.Scheme} [IsNoetherian Y.obj]
  [IsReduced Y.obj] (f : X.obj ⟶ Y.obj) [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
  (J : CompactificationOf (Over.mk f)) (F : ℕ → EtaleModules.{0,0} R X.obj)
local notation "row" n:arg i:arg => (lowerShriekHomology R f J (i)).obj (F (n))
local notation "pull" U:arg => etaleModuleInverseImage.{0,0} R (U).ι
local notation "lisse" U:arg n:arg i:arg => IsFiniteTypeLocallyConstant R (U).toScheme.smallEtaleTopology ((pull U).obj (row n i))

/-- One open at a generic point controls every compact cohomological
degree of a single constructible torsion input. -/
theorem compactResidualRows_commonOpen (F₀ : EtaleModules.{0,0} R X.obj)
    (residual : IsBigSiteConstructibleEtaleModule B X R F₀) (m : ℕ) (hm : 0 < m) (kill : m • 𝟙 F₀ = 0)
    {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V → ∀ i : ℤ, IsFiniteTypeLocallyConstant R
      U.toScheme.smallEtaleTopology ((pull U).obj ((lowerShriekHomology R f J i).obj F₀)) := by
  have : QuasiSeparatedSpace Y.obj := @IsLocallyNoetherian.quasiSeparatedSpace Y.obj (IsNoetherian.toIsLocallyNoetherian)
  let s := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X.obj) (0:ℤ)
  let E := derivedLowerShriek.{0,0} f J R
  have tors : isTorsionPlus.{0,0} R X.obj (s.obj F₀) :=
    isTorsionPlus_of_nsmul_id_eq_zero _ m hm (by rw [←s.map_id,←Functor.map_nsmul,kill,Functor.map_zero])
  have c (i : ℤ) : IsBigSiteConstructibleEtaleModule B Y R ((lowerShriekHomology R f J i).obj F₀) :=
    IsBigSiteConstructibleEtaleModule.of_iso B R ((lowerShriekHomologyIsoSingle R f J i).app F₀).symm
      ((isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B (X:=X) (Y:=Y) f J R).1 (s.obj F₀)
        (fun q ↦ ⟨isConstructibleEtaleModule_homology_singleFunctor residual q,tors q⟩) i)
  have near (s₀ : Finset ℤ) : ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V → ∀ i ∈ s₀, IsFiniteTypeLocallyConstant R U.toScheme.smallEtaleTopology ((pull U).obj ((lowerShriekHomology R f J i).obj F₀)) := by
    induction s₀ using Finset.induction_on with
    | empty => exact ⟨⊤,trivial,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨V,hV,lV⟩ := ih
      obtain ⟨W,w,op,hw,lw⟩ := exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B Y _ (c i) generic
      let v := B.inclusion.map w
      have : IsOpenImmersion v := op
      refine ⟨v.opensRange ⊓ V,⟨hw,hV⟩,?_⟩
      intro U sub q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset R v lw U (by rw [Scheme.Opens.range_ι];exact sub.trans inf_le_left)
      · exact lV U (sub.trans inf_le_right) q hq
  obtain ⟨N,amp⟩ := exists_isZero_lowerShriekHomology_of_nsmul_id_eq_zero R f J
  obtain ⟨V,mem,good⟩ := near (Finset.Icc 0 (N:ℤ))
  refine ⟨V,mem,fun U sub i ↦ ?_⟩
  by_cases bounded : i ∈ Finset.Icc 0 (N:ℤ)
  · exact good U sub i bounded
  · have out : i < 0 ∨ (N:ℤ) < i := by rw [Finset.mem_Icc] at bounded;omega
    let P : ObjectProperty (EtaleModules.{0,0} R U.toScheme) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} U.toScheme.smallEtaleTopology R
    exact P.prop_of_isZero ((pull U).map_isZero (amp F₀ m hm kill i out))

/-- The generic open is chosen using only the cohomology of the first
precision. It works on every smaller open even when the stalks have torsion. -/
theorem compactPrecisionRows_commonOpen (S : ℕ → ShortComplex (EtaleModules.{0,0} R X.obj))
    (seq : ∀ n, (S n).ShortExact) (left : ∀ n, (S n).X₁ ≅ F 0) (middle : ∀ n, (S n).X₂ ≅ F (n+1)) (right : ∀ n, (S n).X₃ ≅ F n)
    (residual : IsBigSiteConstructibleEtaleModule B X R (F 0)) (m : ℕ) (hm : 0 < m) (kill : m • 𝟙 (F 0) = 0)
    {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V → ∀ n : ℕ, ∀ i : ℤ, lisse U n i := by
  obtain ⟨V,mem,good⟩ := compactResidualRows_commonOpen R B f J (F 0) residual m hm kill generic
  let E := derivedLowerShriek.{0,0} f J R
  refine ⟨V,mem,fun U sub ↦ ?_⟩
  let P : ObjectProperty (EtaleModules.{0,0} R U.toScheme) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} U.toScheme.smallEtaleTopology R
  let G := pull U
  have : P.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  have : (P.inverseImage G).IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage P G
  exact prop_singleHomology_of_shortExact_tower E (P.inverseImage G) F S seq left middle right (good U sub)

section Character
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {V : Scheme.{0}} [IrreducibleSpace V] (hV : IsGeometricallyUnibranch V) (x : GeometricPoint V)
local notation "O" => ↥(characterOrder ι ψ)
local instance (W : V.Etale) : HasSheafify (V.smallEtaleTopology.over W) (ModuleCat.{1} (O)) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} V.smallEtaleTopology (O) W

include hV in
/-- On a common lisse open of a dyadically torsion character tower, the
finite marked stalks required by the Leray and excision steps are automatic. -/
theorem finiteLissePrecision_of_dyadicExponents (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) V)
    (localOn : ∀ d, IsFiniteTypeLocallyConstant (O) V.smallEtaleTopology (D.obj d))
    (torsion : ∀ d, ∃ a : ℕ, (2^a : ℕ) • 𝟙 (D.obj d) = 0) : FiniteLissePrecisionAt ι ψ x D := by
  refine ⟨localOn,fun d ↦ ?_⟩
  obtain ⟨a,kill⟩ := torsion d
  let n := 2^a
  have : Finite ((O) ⧸ Ideal.span ({(n : O)} : Set (O))) := by
    simpa only [characterOrderLevel,n,Nat.cast_pow,Nat.cast_ofNat,Ideal.span_singleton_pow] using characterOrderLevel_finite ι ψ a
  have := arithmeticMonodromyTower_finitePrecision hV x D d (localOn d) n kill
  let t := arithmeticMonodromyTowerToStalk x D (Iso.refl (finiteEtaleFiberFunctor x))
  have : IsIso t := isIso_arithmeticMonodromyTowerToStalk hV x D localOn _
  exact Finite.of_equiv _ ((asIso t).app d).toLinearEquiv.toEquiv
end Character
end DimensionGrowth.Deligne
