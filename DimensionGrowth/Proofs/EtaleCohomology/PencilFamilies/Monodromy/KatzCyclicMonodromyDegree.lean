/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicStalkMonodromy
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilWild
import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzFinitePadicSheafComparison
import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkPointRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PointHomFiberComp

/-! The degree of the Galois field of a geometric quadric–cubic row at
any finite precision is prime to the characteristic above a uniform cutoff. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleSpecialization AffineEtaleStalk EtaleCompactSections EllipticArtinSchreier DimensionGrowth.Fourier ProjectivePencil
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Coefficients
variable {X : Scheme.{0}} {C D : Type*} [Category* C] [Category* D]
    [HasColimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} D]
    {Φ : GrothendieckTopology.Point.{0} X.smallEtaleTopology} (a : Φ ⟶ Φ) (E : C ⥤ D)
    [PreservesFilteredColimitsOfSize.{0,0} E] [X.smallEtaleTopology.HasSheafCompose E]
    (F : Sheaf X.smallEtaleTopology C)

private theorem pointAction_comp_id_iff :
    a.sheafFiber.app ((sheafCompose X.smallEtaleTopology E).obj F) = 𝟙 _ ↔ E.map (a.sheafFiber.app F) = 𝟙 _ := by
  let e := (Φ.presheafFiberCompIso E).app F.obj
  have eq := a.sheafFiber_app_comp_presheafFiberCompIso_hom_app E F
  constructor
  · intro h
    rw [h,Category.id_comp] at eq
    exact (cancel_epi e.hom).mp (eq.symm.trans (Category.comp_id _).symm)
  · intro h
    rw [h] at eq
    exact (cancel_mono e.hom).mp (eq.trans ((Category.comp_id _).trans (Category.id_comp _).symm))

private theorem pointAction_iso_id {G : Sheaf X.smallEtaleTopology C} (i : F ≅ G)
    (h : a.sheafFiber.app F = 𝟙 _) : a.sheafFiber.app G = 𝟙 _ := by
  have eq := a.sheafFiber.naturality i.hom
  rw [h, Category.id_comp] at eq
  exact (cancel_epi (Φ.sheafFiber.map i.hom)).mp (eq.trans (Category.comp_id _).symm)

end Coefficients

section Generic
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of (Polynomial K))) [IsProper f]
local notation "D" => (properLine_towerPrincipalLisse f 2).choose
local notation "U" => (Spec (.of (Localization.Away (D))) : Scheme.{0})
local notation "j" => Spec.algebraMap (Polynomial K) (Localization.Away (D))
local notation "v" => (j) ≫ parameterLineChart K
local notation "Λ" m:arg => ZMod (2^(m+1))
local notation "row" m:arg q:arg => (etaleModuleInverseImage.{0,0} (Λ m) (j)).obj (rightDerivedConstantUnit f q (Λ m))
local instance degreePrincipalDomain : IsDomain (Localization.Away (D)) := Localization.Away.isDomain (properLine_towerPrincipalLisse f 2).choose_spec.1
local instance degreePrincipalImmersion : IsOpenImmersion (j) := IsOpenImmersion.of_isLocalization (D)
local notation "point" => curveGeometricGenericPoint K (v)
local notation "L" => RatFunc K
local notation "Ω" => AlgebraicClosure (L)
local notation "coord" => algebraMap (Polynomial K) (L)
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op

/-- Restricting the small integral row to the common lisse open, raising its
universe and restricting scalars preserve its kernel at the geometric generic point. -/
theorem cyclicRowMonodromy_fixed_of_integralStalk (m q : ℕ) (τ : Gal((Ω)/(L)))
    (fixed : stalkAction (coord) ((directImageTower 2 f q).obj (op m)) τ = 1) :
    ((monodromyAction (point)).obj (row m q).obj).ρ
      (curveGenericMonodromy K (v) (τ.restrictNormal (GenericPoint K))) = 1 := by
  let w := Spec.map (CommRingCat.ofHom (algebraMap (L) (Ω)))
  let s := w ≫ puncturedLineGenericPoint K (v)
  let p := Spec.map (CommRingCat.ofHom ((algebraMap (L) (Ω)).comp (coord)))
  have coordEq : puncturedLineGenericPoint K (v) ≫ (j) = Spec.map (CommRingCat.ofHom (coord)) := by
    apply (cancel_mono (parameterLineChart K)).mp
    exact (Category.assoc _ _ _).trans (puncturedLineGenericPoint_comp K (v))
  have proj : s ≫ (j) = p :=
    (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) coordEq).trans (Spec.map_comp _ _).symm)
  let fixPoint := sourceAut_fixesCurveGenericPoint K (v) τ
  let a := smallEtalePointHom (U) (⟨(src τ).hom,fixPoint⟩ : GeometricPoint.Hom (point) (point))
  let b := pointMap (coord) τ
  let T := (directImageTower 2 f q).obj (op m)
  let H := (arithmeticPullback (j) (ModuleCat.{0} ℤ_[2])).obj T
  let e := (arithmeticPointStalkIso (A := ModuleCat.{0} ℤ_[2]) s (j) p proj).app T
  have sq := arithmeticPointStalkIso_pointMap s (j) p proj a b (src τ).hom (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) T
  have orig : b.sheafFiber.app T = 𝟙 _ := ModuleCat.hom_ext fixed
  have small : a.sheafFiber.app H = 𝟙 _ := by
    change e.inv ≫ a.sheafFiber.app H = b.sheafFiber.app T ≫ e.inv at sq
    rw [orig, Category.id_comp] at sq
    exact (cancel_epi e.inv).mp (sq.trans (Category.comp_id _).symm)
  let up := ModuleCat.uliftFunctor.{1,0} ℤ_[2]
  have : PreservesColimitsOfSize.{0,0} up :=
    { preservesColimitsOfShape := ModuleCat.uliftFunctor_preservesColimitsOfShape ℤ_[2] _ }
  let res := ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (p := 2) (m+1))
  have lifted := (pointAction_comp_id_iff a up H).mpr (by rw [small, CategoryTheory.Functor.map_id])
  let c := towerLevel_restrictedCyclicIso 2 f (j) q m
  have restricted : a.sheafFiber.app ((sheafCompose (U).smallEtaleTopology res).obj (row m q)) = 𝟙 _ :=
    pointAction_iso_id a _ c lifted
  have cyclic : a.sheafFiber.app (row m q) = 𝟙 _ := by
    apply res.map_injective
    rw [CategoryTheory.Functor.map_id]
    exact (pointAction_comp_id_iff a res (row m q)).mp restricted
  rw [curveGenericMonodromy_sourceAction]
  exact monodromy_eq_one_of_sourceStalk (Λ m) (puncturedLine_unibranch K (v)) (point) (row m q)
    ((properLine_towerPrincipalLisse f 2).choose_spec.2 m q).2 (src τ) fixPoint cyclic

end Generic

/-- Above a cutoff depending only on ambient dimension all the actual
row monodromy extensions have degree prime to the characteristic. -/
theorem quadricCubic_monodromyDegree_primeTo_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], N < ringChar k →
      ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
        (m q : ℕ), (ringChar k).Coprime (Module.finrank (RatFunc k)
          (cyclicRowMonodromyField (quadricCubic Q F v hq hf).projection m q)) := by
  obtain ⟨N,exp⟩ := quadricCubic_primeToStalkExponent_uniform n
  refine ⟨max 2 N,?_⟩
  intro k _ large Q F v hq hf m q
  let p := ringChar k
  have two : 2 < p := (le_max_left ..).trans_lt large
  let : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (by omega : p ≠ 0)⟩
  let L := RatFunc k
  let Ω := AlgebraicClosure L
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : NeZero (2 : Ω) := ⟨by
    intro h
    have hp := (CharP.cast_eq_zero_iff Ω p 2).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) two) hp⟩
  obtain ⟨e,he,powered⟩ := exp k ((le_max_right ..).trans_lt large) Q F v hq hf L Ω (algebraMap (Polynomial k) L) q m
  apply cyclicRowMonodromyField_degree_primeTo _ m q p
  refine ⟨e,he,?_⟩
  intro σ
  obtain ⟨τ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
  rw [← map_pow]
  exact cyclicRowMonodromy_fixed_of_integralStalk _ m q (τ^e) (powered τ)

end DimensionGrowth.Katz
