/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCurveResidueLevel
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactModuleExt
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallCoefficientTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExt
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualFibres
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalCompactSupportComparison

/-! Finite arithmetic coefficients on a geometric coordinate open of a compactified curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.Frobenius Stacks.GroupCohomology Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.ConstantSheaf
open scoped MatrixGroups
namespace DimensionGrowth.Fourier
open EtaleSiteComparison EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {X U : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
    (g : U ⟶ X) (i : U ⟶ fieldBaseChange (Over.mk j.toBase) Ω) [IsOpenImmersion i]
    (sq : IsPullback g i j.immersion (fieldBaseChangeProj (Over.mk j.toBase) Ω))
    {N : ℕ} (F : EtaleModules.{0,0} (ZMod N) X)
    (G : Sheaf U.smallEtaleTopology (ModuleCat.{0} (ZMod N)))
    (model : (sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (ZMod N))).obj G ≅
      (etaleModuleInverseImage.{0,0} (ZMod N) g).obj F)

local notation "H" d:arg => (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod N)) (d : ℤ)).obj
  ((compactSupportFrobeniusFunctor.{0,0} (ZMod N) f j Ω).obj ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj F))

include sq model in
/-- On a Cartesian geometric open, the actual compact group of a small model of the
pulled-back arithmetic sheaf is the arithmetic geometric compact group, linearly
over its finite coefficient ring. -/
def arithmeticLevel_cartesianCompactEquiv (d : ℕ) :
    (fourierCompactModuleFunctor i (ZMod N) d).obj G ≃ₗ[ZMod N] (H d) := by
  let J := etaleModuleExtensionByZero.{0,0} (ZMod N) i
  let A := (J.mapIso model) ≪≫ (etaleModuleInverseImageExtensionByZeroIso (ZMod N) sq).app F
  let E := extFunctorObj (constantModuleSheaf (ZMod N) (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology) d
  let e : (fourierCompactModuleFunctor i (ZMod N) d).obj G ≃+ (H d) :=
    (compactCohomologyModuleExt i (ZMod N) G d).trans
    (((E.mapIso A).addCommGroupIsoToAddEquiv).trans
      (compactSupportFrobeniusSingleIsoExt (ZMod N) f j Ω F d).symm.addCommGroupIsoToAddEquiv)
  exact LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap N) e.bijective

end BaseChange

section Lisse
variable {N : ℕ} [NeZero N] {X U : Scheme.{0}} (g : U ⟶ X)
    (F : EtaleModules.{0,0} (ZMod N) X)
    (lisse : IsFiniteTypeLocallyConstant (ZMod N) X.smallEtaleTopology F)

include lisse in
/-- The pulled-back arithmetic layer has a small lisse model on any geometric open;
the comparison is an isomorphism of module sheaves on its full small étale site. -/
theorem arithmeticLevel_existsSmallPullback :
    ∃ G : Sheaf U.smallEtaleTopology (ModuleCat.{0} (ZMod N)),
      IsFiniteTypeLocallyConstant (ZMod N) U.smallEtaleTopology
        ((sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (ZMod N))).obj G) ∧
      Nonempty ((sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (ZMod N))).obj G ≅
        (etaleModuleInverseImage.{0,0} (ZMod N) g).obj F) := by
  let T := (etaleModuleInverseImage.{0,0} (ZMod N) g).obj F
  have ht := lccModules_etaleModuleInverseImage N g F lisse
  have finite : IsFiniteLocallyConstant U.smallEtaleTopology
      ((sheafCompose U.smallEtaleTopology (forget (ModuleCat.{1} (ZMod N)))).obj T) := by
    apply isFiniteLocallyConstant_forgetModule U.smallEtaleTopology (ZMod N) T
    refine ⟨fun V ↦ ?_⟩
    obtain ⟨I,V',p,cov,h⟩ := ht V
    refine ⟨I,V',p,cov,fun i ↦ ?_⟩
    obtain ⟨M,fg,e⟩ := h i
    exact ⟨M,(moduleCat_isFG_iff_finite (ZMod N) M).mp fg,e⟩
  obtain ⟨G,⟨a⟩⟩ := Deligne.moduleLift_essImage_of_small U (ZMod N) T
    (Deligne.finiteLocallyConstantModule_smallSections U (ZMod N) T finite)
  exact ⟨G, isFiniteTypeLocallyConstant_congr _ _ a.symm ht, ⟨a⟩⟩
end Lisse

section Arithmetic
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] [IsNoetherian X.obj]
    (x : GeometricPoint X.obj) {r ℓ : ℕ} [Fact ℓ.Prime]
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (ℓ ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ)
    (f : X.obj ⟶ Spec (.of k)) (J : CompactificationOf (Over.mk f))
local notation "A" => representationLAdicSheaf B X x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ hρ
local notation "p₁" => pullback.fst f (specAlgebraMap k Ω)
local notation "u" => compactificationFieldBaseChangeImmersion f J Ω

/-- Every finite layer of the arithmetic lattice has a small lisse model on the
actual geometric fibre; the same model computes the geometric arithmetic compact
cohomology in all degrees. -/
theorem arithmeticMonodromy_geometricCompactLevel (n : ℕ) :
    ∃ G : Sheaf (pullback f (specAlgebraMap k Ω)).smallEtaleTopology (ModuleCat.{0} (ZMod (ℓ^(n+1)))),
      IsFiniteTypeLocallyConstant (ZMod (ℓ^(n+1))) _ ((sheafCompose (pullback f (specAlgebraMap k Ω)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (ZMod (ℓ^(n+1))))).obj G) ∧
      Nonempty ((sheafCompose (pullback f (specAlgebraMap k Ω)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (ZMod (ℓ^(n+1))))).obj G ≅ (etaleModuleInverseImage.{0,0} _ (p₁)).obj
        (LAdicSheaf.etaleLevel B X ℓ (A) n)) ∧ ∀ d : ℕ,
      Nonempty ((fourierCompactModuleFunctor (u) _ d).obj G ≃ₗ[ZMod (ℓ^(n+1))]
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod (ℓ^(n+1)))) (d : ℤ)).obj
          (compactSupportFrobeniusCohomology.{0,0} (ZMod (ℓ^(n+1))) f J Ω (LAdicSheaf.levelComplex B X ℓ (A) n))) := by
  let F := LAdicSheaf.etaleLevel B X ℓ (A) n
  letI : NeZero (ℓ^(n+1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨G,loc,⟨m⟩⟩ := arithmeticLevel_existsSmallPullback (p₁) F
    (isFiniteTypeLocallyConstant_etaleLevel_representationLAdicSheaf B X x ρ hρ n)
  exact ⟨G,loc,⟨m⟩,fun d ↦ ⟨arithmeticLevel_cartesianCompactEquiv f J (p₁) (u)
    (isPullback_compactificationFieldBaseChange f J Ω) F G m d⟩⟩
end Arithmetic
end DimensionGrowth.Fourier
