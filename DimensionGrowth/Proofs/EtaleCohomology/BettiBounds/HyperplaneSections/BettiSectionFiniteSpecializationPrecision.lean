/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationScalars
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceRelativePrecision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationSpread
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

/-! At a fixed geometric parameter, the residue sheaf controls the
specializations of all integral levels, each over its own coefficient ring. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {U X Y : Scheme.{0}} (b : U ⟶ X) [IsOpenImmersion b]
  {K : Type} [Field K] (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (g : Spec (.of K) ⟶ Y)
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "π" n:arg => PadicInt.toZModPow (p:=2) (n+1)
local notation "S₀" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "res" n:arg => etaleModuleRestriction.{0,0} (Λ n) b
local notation "V" n:arg F:arg => (etaleModuleDirectImage.{0,0} (Λ n) b).rightDerivedFunctorPlus.obj
    ((S₀).obj ((res n).obj F))
variable (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} ℤ_[2] U) (steps : Deligne.HasFirstCoefficientReductions 2 T)
    (F : ∀ n : ℕ, EtaleModules.{0,0} (Λ n) X)
    (model : ∀ n : ℕ, Nonempty (T.obj (op n) ≅ (etaleModuleRestrictScalars (π n) U).obj
      ((etaleModuleRestriction.{0,0} (Λ n) b).obj (F n))))

include steps model in
theorem specializedComplement_vanish_at_all_precisions (q : ℤ)
    (first : IsZero (compactFibreGroup (Λ 0) f j g (V 0 (F 0)) q)) (n : ℕ) :
    IsZero (compactFibreGroup (Λ n) f j g (V n (F n)) q) := by
  let D := parameterComplementFunctor b f j g ℤ_[2]
  let Uq := singleHomology D q
  have equiv (a : ℕ) : IsZero ((Uq).obj (T.obj (op a))) ↔
      IsZero (compactFibreGroup (Λ a) f j g (V a (F a)) q) := by
    let G := ModuleCat.restrictScalars.{1} (π a)
    let v := (V a (F a))
    let e := (parameterComplementSingleScalarIso (π a) b f j g ((res a).obj (F a)) q).symm ≪≫ G.mapIso
      (parameterCompactGroupIso (Λ a) f j g v (isTorsionPlus_of_finite (Λ a) _ v) q)
    let t := (D ⋙ (H q)).mapIso ((StacksDraft.DerivedSectionsComparison.singlePlusQIso _).app (T.obj (op a)) ≪≫
      (S₀).mapIso (model a).some) ≪≫ e
    constructor
    · intro h
      have z := h.of_iso t.symm
      apply (IsZero.iff_id_eq_zero _).2
      apply G.map_injective
      exact z.eq_of_src _ _
    · intro h
      exact (G.map_isZero h).of_iso t
  exact (equiv n).1 (BettiIncidenceBaseChange.singleHomology_vanish_at_every_level D T steps q ((equiv 0).2 first) n)

/-- Compact group of the pulled-back native finite-level sheaf on a fibre. -/
abbrev nativeFibreGroup (R : Type) [CommRing R] (M : EtaleModules.{0,0} R X) (q : ℤ) :=
  (compactlySupportedCohomologyGroup.{0,0} K (pullback.snd f g)
      (j.baseChange (IsPullback.of_hasPullback f g)) R q).obj
    ((S₀).obj ((etaleModuleInverseImage.{0,0} R (pullback.fst f g)).obj M))

section ClosedPoint
variable {m : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω] [NeZero (2:Ω)]
  (k : Type) [Field k] [Fintype k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  {I : Type} [Finite I] (dd : I → ℤ)
  {A Z W : Scheme.{0}} [IsNoetherian A] [CompactSpace Z] (v : Z ⟶ A) [IsClosedImmersion v]
  (o : W ⟶ A) [IsOpenImmersion o] (ranges : Set.range o.base = (Set.range v.base)ᶜ)
  (π₀ : A ⟶ Spec (.of Ω)) (d : ℕ) [SmoothOfRelativeDimension (d+1) π₀] [SmoothOfRelativeDimension d (v ≫ π₀)]
  (h : A ⟶ Spec (.of (MvPolynomial (Fin m) Ω))) [IsSeparated h] [QuasiCompact h] [LocallyOfFinitePresentation h]
  (J : CompactificationOf (Over.mk h)) (JZ : CompactificationOf (Over.mk (v ≫ h)))
  (p : GeometricPoint (Spec (.of (MvPolynomial (Fin m) Ω)))) (η : PrimeSpectrum (MvPolynomial (Fin m) Ω))
  (hη : η ∈ genericPoints _) (hp : p.LiesOver η)
  (M : ∀ n : ℕ, EtaleModules.{0,0} (Λ n) A)
  (lisse : ∀ n, Stacks.ConstantSheaf.IsLocallyConstantWith (Λ n) A.smallEtaleTopology
    (fun E ↦ Module.Free (Λ n) E ∧ Module.Finite (Λ n) E) (M n))
  (T₀ : ℕᵒᵖ ⥤ EtaleModules.{0,0} ℤ_[2] W) (red : Deligne.HasFirstCoefficientReductions 2 T₀)
  (models : ∀ n : ℕ, Nonempty (T₀.obj (op n) ≅ (etaleModuleRestrictScalars (π n) W).obj
      ((etaleModuleRestriction.{0,0} (Λ n) o).obj (M n))))

include ranges π₀ d lisse red models hη hp in
/-- On a single arithmetic closed normalized hyperplane all finite-level native
compact groups admit surjections in all the specified complementary degrees. -/
theorem exists_closedParameter_allPrecisionSurjections
    (gen : ∀ i, IsZero (compactFibreGroup (ZMod 2) h J p.hom (binaryComplementComplex o (M 0)) (2+dd i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin m) k))) ∧
      ∀ (i : I) (n : ℕ), ∃ t :
        nativeFibreGroup (v ≫ h) JZ (normalizedParameter Ω fun a ↦ (x a : Ω)) (Λ n)
          ((etaleModuleInverseImage.{0,0} (Λ n) v).obj (M n)) (dd i) ⟶
        nativeFibreGroup h J (normalizedParameter Ω fun a ↦ (x a : Ω)) (Λ n) (M n) (2+dd i),
        Function.Surjective t := by
  obtain ⟨L,fd,x,closed,z⟩ := exists_closedParameter_compactVanishing k (fun _ : I ↦ A)
    (fun _ ↦ h) (fun _ ↦ J) (fun i ↦ 2+dd i) η hη p hp (fun _ ↦ binaryComplementComplex o (M 0))
    (fun _ ↦ binaryComplementComplex_constructible o v ranges π₀ d (M 0) (lisse 0)) gen
  let g' := normalizedParameter Ω fun a ↦ (x a : Ω)
  refine ⟨L,fd,x,closed,fun i n ↦ ?_⟩
  have hn : IsUnit ((2^(n+1):ℕ):Ω) := by simpa using (NeZero.ne (2:Ω)).isUnit.pow (n+1)
  have vanish := specializedComplement_vanish_at_all_precisions o h J g' T₀ red M models (2+dd i) (z i) n
  obtain ⟨t,ht⟩ := compactFibreSurjection_of_relativeVanishing h J g' v o ranges π₀ d JZ (2^(n+1)) hn (M n) (lisse n) (dd i) vanish
  let e := compactFibreSingleIso (Λ n) (v ≫ h) JZ g' ((etaleModuleInverseImage.{0,0} (Λ n) v).obj (M n)) (dd i)
  let a := compactFibreSingleIso (Λ n) h J g' (M n) (2+dd i)
  exact ⟨e.inv ≫ t ≫ a.hom, a.toLinearEquiv.surjective.comp (ht.comp e.toLinearEquiv.symm.surjective)⟩

end ClosedPoint
end DimensionGrowth.BettiPhaseGraph.GenericFlag
