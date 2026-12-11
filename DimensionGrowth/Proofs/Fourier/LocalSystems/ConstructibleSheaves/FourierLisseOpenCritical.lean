/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCriticalDegree
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePointSupport
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.SliceEquivalence.Sheaves

/-! Testing the affine cohomological dimension in one degree on extensions by
zero of finite type locally constant coefficients on dense open subschemes. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab₁" => AddCommGrpCat.{1}
local instance moduleSmallLimits (Λ : Type 1) [CommRing Λ] :
    HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) := hasLimitsOfSizeOfUnivLE _

/-- Over a reduced irreducible scheme a locally closed stratum meeting
the generic point is already an open subscheme with its induced structure. -/
theorem fourierGenericStratum_isOpenImmersion {P X : Scheme.{0}} [IsReduced X] [IrreducibleSpace X]
    (f : P ⟶ X) [IsImmersion f] (h : genericPoint X ∈ Set.range f.base) : IsOpenImmersion f := by
  have cl : closure (Set.range f.base) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact closure_mono (Set.singleton_subset_iff.mpr h)
  have openRange : IsOpen (Set.range f.base) := by
    have eq := coborder_inter_closure (s := Set.range f.base)
    rw [cl, Set.inter_univ] at eq
    rw [← eq]
    exact f.isLocallyClosed_range.isOpen_coborder
  let U : X.Opens := ⟨Set.range f.base, openRange⟩
  let l := IsOpenImmersion.lift U.ι f U.range_ι.ge
  have fac : l ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsImmersion (l ≫ U.ι) := fac.symm ▸ ‹IsImmersion f›
  have : IsImmersion l := IsImmersion.of_comp l U.ι
  have surj : Surjective l := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := x.property
    refine ⟨y, U.ι.isOpenEmbedding.injective ?_⟩
    change (l ≫ U.ι).base y = x.val
    rwa [fac]
  have : IsClosedImmersion l := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Set.range_eq_univ.mpr surj.surj]; exact isClosed_univ)
  have : IsIso l := isIso_of_isClosedImmersion_of_surjective l
  rw [← fac]
  infer_instance

section Restriction
variable (B : BigEtaleSite.{0}) {X U : B.Scheme} (j : U ⟶ X) [Etale (B.inclusion.map j)]
  (Λ : Type 1) [CommRing Λ]
local notation "A" => ModuleCat.{1} Λ
local notation "J" Y:arg => SmallEtale.topology B (Y).obj (Y).property
local notation "siteEquiv" Y:arg => SmallEtale.sheafEquiv B (Y).obj (Y).property A
local instance : (Scheme.Etale.smallEtaleCompose (B.inclusion.map j)).IsContinuous
    U.obj.smallEtaleTopology X.obj.smallEtaleTopology :=
  Scheme.Etale.smallEtaleCompose_isContinuous _
local notation "R" => (Scheme.Etale.smallEtaleCompose (B.inclusion.map j)).sheafPushforwardContinuous A
  U.obj.smallEtaleTopology X.obj.smallEtaleTopology

/-- On an étale open, base change of a bounded-site module transports to
restriction on the full small étale site. Both restrictions are composition. -/
def fourierEtale_restrictModuleIso (M : Sheaf (J X) A) :
    (R).obj ((siteEquiv X).functor.obj M) ≅ (siteEquiv U).functor.obj
      (((smallEtaleBaseChange B j).sheafPullback A (J X) (J U)).obj M) := by
  let V : SmallEtale B X.obj X.property := ⟨Over.mk j, ‹Etale (B.inclusion.map j)›⟩
  have : (smallEtalePostcompose B X.obj X.property V).IsContinuous (J U) (J X) :=
    smallEtalePostcompose_isContinuous B X.obj X.property V
  let P := (smallEtalePostcompose B X.obj X.property V).sheafPushforwardContinuous A (J U) (J X)
  let N := (siteEquiv X).functor.obj M
  let post : (siteEquiv U).inverse.obj ((R).obj N) ≅ P.obj ((siteEquiv X).inverse.obj N) := Iso.refl _
  exact ((siteEquiv U).counitIso.app _).symm ≪≫ (siteEquiv U).functor.mapIso
    (post ≪≫ P.mapIso ((siteEquiv X).unitIso.app M).symm ≪≫
      ((smallEtaleSheafPullbackIsoPostcompose B X.obj X.property V A).app M).symm)
end Restriction

variable (K : Type) [Field K] (m d : ℕ)
local notation "Xₙ" d:arg => Spec (.of (MvPolynomial (Fin d) K))
local notation "ambient" => Xₙ (d+1)
local notation "B" => BigEtaleSite.containing (ambient)
local notation "S" => (B).obj (ambient) (BigEtaleSite.contains_containing (ambient))
local notation "Λ" => ULift.{1} (ZMod m)
local notation "A" => ModuleCat.{1} (Λ)
local notation "J" U:arg => SmallEtale.topology (B) (U).obj (U).property
local notation "siteEquiv" U:arg => SmallEtale.sheafEquiv (B) (U).obj (U).property A

/-- The sheaf is only required on the nonempty open. The extension by zero
and the critical cohomology are taken on the whole affine space. -/
def FourierLisseOpenCritical : Prop :=
  ∀ (U : (B).Scheme) (j : U ⟶ (S)) [IsOpenImmersion ((B).inclusion.map j)] [Nonempty U.obj]
    (N : Sheaf (J U) A), Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) (J U) N →
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} ((B).inclusion.map j)).obj
      ((sheafCompose U.obj.smallEtaleTopology (forget₂ A Ab₁)).obj ((siteEquiv U).functor.obj N))) (d+2))

/-- The preceding dimension controls the closed complement. Consequently
the whole affine bound follows by testing finite local systems on opens. -/
theorem fourierAffineSpaceBound_of_lisseOpenCritical (pos : 0 < m)
    (previous : FourierAnnihilatorBound (Xₙ d) m d) (test : FourierLisseOpenCritical K m d) :
    FourierAnnihilatorBound (ambient) m (d+1) := by
  apply (fourierAnnihilatorBound_iff_constructibleCritical (ambient) m (d+1) pos).mpr
  intro M hc
  have : IsReduced (S).obj := inferInstanceAs (IsReduced (ambient))
  obtain ⟨strata,lisse⟩ := hc ⟨⊤, isAffineOpen_top (ambient)⟩
  let η := genericPoint (ambient)
  have cov : η ∈ ⋃ i, Set.range ((B).inclusion.map (strata.inclusion i)).base := strata.covers ▸ trivial
  obtain ⟨i,pt⟩ := Set.mem_iUnion.mp cov
  let U := strata.piece i
  let j : U ⟶ (S) := strata.inclusion i
  have : IsImmersion ((B).inclusion.map j) := strata.isImmersion i
  have : IsOpenImmersion ((B).inclusion.map j) := fourierGenericStratum_isOpenImmersion (X := (ambient)) _ pt
  have : Nonempty U.obj := ⟨pt.choose⟩
  have lc := lisse i
  have : (smallEtaleBaseChange (B) j).IsContinuous (J (S)) (J U) := smallEtaleBaseChange_isContinuous (B) j
  let N := ((smallEtaleBaseChange (B) j).sheafPullback A (J (S)) (J U)).obj M
  let G := (siteEquiv (S)).functor.obj M
  let fgt := sheafCompose (ambient).smallEtaleTopology (forget₂ A Ab₁)
  let F := fgt.obj G
  have ann : m • 𝟙 G = 0 := by
    apply (sheafToPresheaf (ambient).smallEtaleTopology A).map_injective
    ext W x
    change m • x = 0
    have hm : (m : Λ) = 0 := ULift.ext (ZMod.natCast_self m)
    rw [← Nat.cast_smul_eq_nsmul (Λ), hm, zero_smul]
  have : fgt.Additive := fgt.additive_of_preserves_binary_products
  let f := (B).inclusion.map j
  let H := Stacks.EtaleCohomology.extensionByZero.{0,0} f ⋙ Sheaf.functorH.{1} (ambient).smallEtaleTopology (d+2)
  let e := (sheafCompose U.obj.smallEtaleTopology (forget₂ A Ab₁)).mapIso (fourierEtale_restrictModuleIso (B) j (Λ) M)
  let idOpen := (H.mapIso e).addCommGroupIsoToAddEquiv
  let lift := (AddEquiv.ofBijective _ (fourierAffineSpace_denseOpen_counit (U := U.obj) d m previous f F
    (EtaleCompactSections.coefficientAnnihilator_map fgt ann) (d+1) (by omega))).symm
  exact ⟨fun x y ↦ lift.injective (idOpen.injective ((test U j N lc).elim _ _))⟩

/-- Over a separably closed field the zero-dimensional start is acyclic.
Thus lisse coefficients on dense opens supply every affine induction step. -/
theorem fourierAffineBounds_of_lisseOpens [IsSepClosed K] (pos : 0 < m)
    (test : ∀ e, FourierLisseOpenCritical K m e) (n : ℕ) :
    FourierAnnihilatorBound (Xₙ n) m n := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm
    have : Module.Finite K (MvPolynomial (Fin 0) K) := Module.Finite.equiv e.toLinearEquiv
    let f := Spec.algebraMap K (MvPolynomial (Fin 0) K)
    have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    intro F _ q hq
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    exact fourierClosedFinite_positive f F b
  | succ n ih => exact fourierAffineSpaceBound_of_lisseOpenCritical K m n pos ih (test n)

/-- In the affine part of `Claim.fourierSupport` it suffices to bound the extensions by zero
of locally constant finite type binary modules in their critical degree. -/
theorem geometricRanks_fourierSupport_of_lisseOpenCritical (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (opens : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierLisseOpenCritical (Alg k) 2 e)
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_affineBinaryBound E ι fourier
    (fun k _ _ odd e ↦ fourierAffineBounds_of_lisseOpens (Alg k) 2 (by decide) (opens k odd) (e+2)) top

end DimensionGrowth
