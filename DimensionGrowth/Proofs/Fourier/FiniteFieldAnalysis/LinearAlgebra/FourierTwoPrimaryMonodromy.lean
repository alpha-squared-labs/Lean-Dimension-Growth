/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveReduction
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FundamentalGroupLocallyConstant.FibreStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiberUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ZModGeometricFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ModuleFiltrationTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm

/-! Euler–Poincaré for finite local systems with two-group geometric
monodromy on a punctured projective line. The filtration is on the
original open, and its length is read at an actual geometric stalk. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier ArtinSchreierInfinity
open scoped TensorProduct
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section LocalSystem
variable {S : Type} [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}}
local notation "J" => U.smallEtaleTopology
local notation "q" => ZMod.castHom (by decide : 2 ∣ 2) S


/-- The underlying binary sheaf of the given local system over a finite
field of characteristic two is locally constant of finite type. -/
theorem binaryRestriction_lisse (system : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem (S := S) (X := U) system)) :
    zmodFiniteTypeLocallyConstant 2 U
      ((restrictScalarsSheafNoncomm.{1} (q) (J)).obj (liftedResidualSystem (S := S) (X := U) system)) := by
  have weak (R : Type) [CommRing R] (v : U.Etale) : HasWeakSheafify ((J).over v) (ModuleCat.{1} R) := by
    have := Stacks.ModuleSheaf.hasSheafify_moduleCat.{1} R ((J).over v)
    infer_instance
  refine isFiniteTypeLocallyConstant_restrictScalarsSheafNoncomm (q) (J) ?_ (liftedResidualSystem (S := S) (X := U) system) lisse
  intro M finite
  have := (ModuleCat.isFG_iff _).mp finite
  have : Finite M := Module.finite_of_finite S
  have : Finite ((ModuleCat.restrictScalars.{1} (q)).obj M) := ‹Finite M›
  exact (ModuleCat.isFG_iff _).mpr Module.Finite.of_finite

variable [IrreducibleSpace U]

local notation "site₀" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "baseObj" => (site₀).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "restricted" A:arg => (restrictScalarsSheafNoncomm.{1} (q) (J)).obj (liftedResidualSystem (S := S) (X := U) A)

/-- The finite étale cover representing the additive fibre of the residual sheaf. -/
def residualFibreCover (system : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem (S := S) (X := U) system)) : FiniteEtaleOver U :=
  (representingCover (site₀) (baseObj)).obj (zmodFibreSetSheaf 2 (site₀) (baseObj) ⟨restricted system, binaryRestriction_lisse (U := U) (S := S) system lisse⟩)

/-- The actual permutation representation of the geometric fundamental
group on the finite fibre of this cover at the chosen point. -/
abbrev residualFibreAction (system : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem (S := S) (X := U) system)) (x : GeometricPoint U) :=
  MulAction.toPermHom (EtaleFundamentalGroup U x) ((finiteEtaleFiberFunctor x).obj (residualFibreCover (U := U) system lisse))

/-- The actual stalk in the original coefficient universe and the fibre
of the representing finite étale cover have the same underlying set. -/
@[no_expose] def residualCoverStalkEquiv (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem F)) (x : GeometricPoint U) :
    ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).obj F ≃
      (finiteEtaleFiberFunctor x).obj (residualFibreCover (U := U) F lisse) := by
  let Φ := Scheme.pointSmallEtale x.hom
  let forgetS := forget (ModuleCat.{0} S)
  let up := uliftFunctor.{1,0}
  let small := (Φ.presheafFiberCompIso forgetS).app F.obj
  let lifted := (Φ.presheafFiberCompIso up).app (F.obj ⋙ forgetS)
  let charts := neighborhoodInclusionPublic (site₀) U (baseObj).property x
  let changeSite := Functor.Final.colimitIso charts.op
    ((Functor.Elements.π Φ.fiber).op ⋙ (F.obj ⋙ forgetS) ⋙ up)
  let represented := (finiteLocallyConstantStalkIso (site₀) (baseObj) x).app
    (zmodFibreSetSheaf 2 (site₀) (baseObj) ⟨restricted F, binaryRestriction_lisse (U := U) F lisse⟩)
  exact small.toEquiv.symm.trans (Equiv.ulift.symm.trans (lifted.toEquiv.symm.trans
    (changeSite.toEquiv.symm.trans (represented.toEquiv.trans Equiv.ulift))))

/-- A two-group monodromy image gives a filtration on the original open
by constant binary sheaves, without a further étale cover. -/
theorem binaryFiltration_of_twoPrimary (system : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem (S := S) (X := U) system)) (x : GeometricPoint U) (image : IsPGroup 2 (residualFibreAction (U := U) system lisse x).range) :
    ∃ n, HasConstantFiltration (AddCommGrpCat.of (ULift.{1} (ZMod 2))) n (liftedCurveAbelian (U := U) (S := S) system) := by
  let Y := residualFibreCover (U := U) system lisse
  let ρ := residualFibreAction (U := U) system lisse x
  have powers (σ : EtaleFundamentalGroup U x) : ∃ a : ℕ, ∀ y : (finiteEtaleFiberFunctor x).obj Y,
      ((σ^(2^a)).asIso.app Y).hom y = y := by
    obtain ⟨a,eq⟩ := image (ρ.rangeRestrict σ)
    have h : ρ (σ^(2^a)) = 1 := (map_pow ρ σ _).trans (congrArg Subtype.val eq)
    exact ⟨a, fun y ↦ congrArg (fun e : Equiv.Perm _ ↦ e y) h⟩
  obtain ⟨Z, head, last⟩ := exists_relSeries_constantRankOneStep_of_monodromy (B := site₀) (X := baseObj) (x := x)
    Nat.prime_two (restricted system) (binaryRestriction_lisse (U := U) (S := S) system lisse) Y (Iso.refl _) powers
  refine ⟨Z.length, ?_⟩
  exact hasConstantFiltration_forgetZMod_of_relSeries Z head last

/-- The compact Euler characteristic in the original residual coefficient
field, for every rank and any two-group geometric monodromy image. -/
theorem twoPrimaryCurveEuler (system : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty U S (liftedResidualSystem (S := S) (X := U) system)) (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j] [Finite (punctures K j)]
    (x : GeometricPoint U) (image : IsPGroup 2 (residualFibreAction (U := U) system lisse x).range)
    (Φ : (J).Point.{0}) :
    (finrank S ((fourierCompactModuleFunctor j S 0).obj system) : ℤ) -
      finrank S ((fourierCompactModuleFunctor j S 1).obj system) +
      finrank S ((fourierCompactModuleFunctor j S 2).obj system) =
      (finrank S ((Φ.sheafFiber (A := ModuleCat.{0} S)).obj system) : ℤ) * (2 - Nat.card (punctures K j)) := by
  obtain ⟨n, filt⟩ := binaryFiltration_of_twoPrimary (U := U) system lisse x image
  exact filteredModuleCurveEuler K j system Φ filt

end LocalSystem

section Curve
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} (Q : CurveReduction E L)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "τ" => extendLattice (κ) Q.ρ

/-- Every element of a two-group residual image acts unipotently. -/
theorem CurveReduction.unipotent_of_twoPrimary (image : IsPGroup 2 (τ).asGroupHom.range)
    (g : GeometricGroup (Alg k)) : IsNilpotent ((τ) g - 1) := by
  let W := (κ) ⊗[Q.R] Q.V
  rcases subsingleton_or_nontrivial (Module.End (κ) W) with trivial | nontrivial
  · exact ⟨1, Subsingleton.elim _ _⟩
  have : CharP (Module.End (κ) W) 2 := charP_of_injective_algebraMap (algebraMap (κ) (Module.End (κ) W)).injective 2
  obtain ⟨a, eq⟩ := image ((τ).asGroupHom.rangeRestrict g)
  have order : ((τ) g)^(2^a) = 1 :=
    congrArg (fun h : (τ).asGroupHom.range ↦ (h.val.val : Module.End (κ) W)) eq
  exact ⟨2^a, by rw [sub_pow_char_pow_of_commute (R := Module.End (κ) W) 2 a (Commute.one_right ((τ) g)), order, one_pow, sub_self]⟩

/-- GOS on a common integral curve model when its geometric sheaf and
generic residual actions have two-group image. The residual compact
ranks are compared on the same open and with the same coefficient field. -/
theorem CurveReduction.curveFormula_of_twoPrimaryMonodromy [NeZero (2 : Alg k)]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine (Alg k)) [IsOpenImmersion j] [IrreducibleSpace U]
    (boundary : P ≃ punctures (Alg k) j) (x : GeometricPoint U) (Φ : U.smallEtaleTopology.Point.{0})
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} (κ))) (lisse : ftlcProperty U (κ) (liftedResidualSystem F))
    (image : IsPGroup 2 (residualFibreAction (U := U) F lisse x).range) (generic : IsPGroup 2 (τ).asGroupHom.range)
    (rank : finrank (κ) ((Φ.sheafFiber (A := ModuleCat.{0} (κ))).obj F) = finrank Q.R Q.V)
    (low : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
      (fourierCompactModuleFunctor j (κ) d.val).obj F))
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    CurveFormula E L ∧ ∀ y, E.swan L y = 0 := by
  obtain ⟨n,filt⟩ := binaryFiltration_of_twoPrimary (U := U) F lisse x image
  have unip (y : P) (t : ℝ) (_ : 0 < t) (g : upperAt (RatFunc (Alg k)) (Q.O y) t) :=
    Q.unipotent_of_twoPrimary generic g.val
  exact ⟨Q.curveFormula_of_filteredResidual j boundary Φ F filt rank unip low off,
    fun y ↦ Q.swan_eq_zero_of_residualUnipotent y (unip y)⟩

/-- The residual sheaf on the actual punctured line, with the generic
Galois action and the geometric fibre identified equivariantly. -/
structure ResidualCurveRealization where
  U : Scheme.{0}
  j : U ⟶ binaryProjectiveLine (Alg k)
  [immersion : IsOpenImmersion j]
  [irreducible : IrreducibleSpace U]
  boundary : P ≃ punctures (Alg k) j
  F : Sheaf U.smallEtaleTopology (ModuleCat.{0} (κ))
  lisse : ftlcProperty U (κ) (liftedResidualSystem F)
  fibre : ((κ) ⊗[Q.R] Q.V) ≃ (finiteEtaleFiberFunctor (curveGeometricGenericPoint (Alg k) j)).obj
    (residualFibreCover (U := U) F lisse)
  equivariant : ∀ g v, fibre ((τ) g v) = residualFibreAction (U := U) F lisse
    (curveGeometricGenericPoint (Alg k) j) (curveGenericMonodromy (Alg k) j g) (fibre v)
  compact : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
    (fourierCompactModuleFunctor j (κ) d.val).obj F)
  off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)

attribute [local instance] ResidualCurveRealization.immersion ResidualCurveRealization.irreducible

variable {Q} (A : ResidualCurveRealization Q)

abbrev ResidualCurveRealization.x : GeometricPoint A.U := curveGeometricGenericPoint (Alg k) A.j

abbrev ResidualCurveRealization.genericMap : GeometricGroup (Alg k) →ₜ* EtaleFundamentalGroup A.U A.x :=
  curveGenericMonodromy (Alg k) A.j

/-- A bijection with the actual finite cover fibre determines the stalk
rank over the original residue field. -/
theorem ResidualCurveRealization.stalk_rank :
    finrank (κ) (((Scheme.pointSmallEtale A.x.hom).sheafFiber (A := ModuleCat.{0} (κ))).obj A.F) = finrank Q.R Q.V := by
  let W := (κ) ⊗[Q.R] Q.V
  let M := ((Scheme.pointSmallEtale A.x.hom).sheafFiber (A := ModuleCat.{0} (κ))).obj A.F
  let e : M ≃ W := (residualCoverStalkEquiv (U := A.U) A.F A.lisse A.x).trans A.fibre.symm
  have : Finite W := Module.finite_of_finite (κ)
  have : Finite M := Finite.of_equiv W e.symm
  have size := binaryLength_congr e
  rw [binaryLength_module (κ) M, binaryLength_module (κ) W] at size
  have rank : finrank (κ) M = finrank (κ) W := by exact_mod_cast mul_right_cancel₀ (binaryLength_field_pos (κ)).ne' size
  exact rank.trans Module.finrank_baseChange

/-- On a common fibre a two-group geometric image forces the generic
residual image to be a two-group as well. -/
theorem ResidualCurveRealization.generic_twoPrimary
    (image : IsPGroup 2 (residualFibreAction (U := A.U) A.F A.lisse A.x).range) :
    IsPGroup 2 (τ).asGroupHom.range := by
  let act := residualFibreAction (U := A.U) A.F A.lisse A.x
  rintro ⟨_,g,rfl⟩
  obtain ⟨a,eq⟩ := image (act.rangeRestrict (A.genericMap g))
  have h : act (A.genericMap (g^(2^a))) = 1 := by
    rw [map_pow, map_pow]
    exact congrArg Subtype.val eq
  refine ⟨a, Subtype.ext (Units.ext ?_)⟩
  change ((τ) g)^(2^a) = 1
  rw [← map_pow]
  apply LinearMap.ext
  intro v
  apply A.fibre.injective
  exact (A.equivariant (g^(2^a)) v).trans (congrArg (fun e : Equiv.Perm _ ↦ e (A.fibre v)) h)

/-- The generic and geometric images have the same two-group criterion.
Surjectivity at the generic point lets every geometric automorphism be tested
on the residual lattice over the coordinate field. -/
theorem ResidualCurveRealization.twoPrimary_iff :
    IsPGroup 2 (residualFibreAction (U := A.U) A.F A.lisse A.x).range ↔ IsPGroup 2 (τ).asGroupHom.range := by
  refine ⟨A.generic_twoPrimary, ?_⟩
  intro image
  let act := residualFibreAction (U := A.U) A.F A.lisse A.x
  rintro ⟨_,γ,rfl⟩
  obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective (Alg k) A.j γ
  obtain ⟨a,order⟩ := image ((τ).asGroupHom.rangeRestrict g)
  have trivial : (τ) (g^(2^a)) = 1 := (map_pow (τ) g _).trans
    (congrArg (fun h : (τ).asGroupHom.range ↦ (h.val.val : Module.End (κ) ((κ) ⊗[Q.R] Q.V))) order)
  refine ⟨a, Subtype.ext (Equiv.ext ?_)⟩
  intro y
  obtain ⟨v,rfl⟩ := A.fibre.surjective y
  change ((act (A.genericMap g))^(2^a)) (A.fibre v) = A.fibre v
  rw [← map_pow, ← map_pow, ← A.equivariant, trivial]
  rfl

/-- The curve formula and every Swan conductor for the common model
with two-primary monodromy, tested only on the geometric sheaf. -/
theorem ResidualCurveRealization.curveFormula_of_twoPrimary [NeZero (2 : Alg k)]
    (image : IsPGroup 2 (residualFibreAction (U := A.U) A.F A.lisse A.x).range) :
    CurveFormula E L ∧ ∀ y, E.swan L y = 0 :=
  Q.curveFormula_of_twoPrimaryMonodromy A.j A.boundary A.x (Scheme.pointSmallEtale A.x.hom) A.F A.lisse image
    (A.generic_twoPrimary image) A.stalk_rank A.compact A.off

/-- Integral curve models for the realization. The finite-coefficient
Euler formula is required on the generic residual lattice only when
its image has order divisible by an odd prime. -/
def IntegralCurveMonodromyModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ Q : CurveReduction E L, Nonempty (ResidualCurveRealization Q) ∧
      (¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range → Q.ResidueFormula)

theorem curveFormula_of_monodromyModels {E : EtaleData} {k : Type} [Field k] [Fintype k]
    {P : Finset (Point (Alg k) 2)} (models : IntegralCurveMonodromyModels E)
    (L : E.curveSystem k P) (odd : ringChar k ≠ 2) : CurveFormula E L := by
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨Q,⟨A⟩,other⟩ := models k P L odd
  by_cases image : IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range
  · exact (A.curveFormula_of_twoPrimary (A.twoPrimary_iff.mpr image)).1
  · exact Q.curveFormula (other image)

end Curve
end DimensionGrowth.Fourier
