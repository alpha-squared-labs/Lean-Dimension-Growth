/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineHigherDirectImageSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleProperVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing

/-! The affine direct-image support bound in the Fourier t-exactness argument.
Stacks 0F0X computes the bound on ordinary torsion sheaves. Postnikov
truncations give its signed version for bounded complexes. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000
variable (k : Type) [Field k] (Λ : Type) [CommRing Λ]
local notation "H" q => DerivedCategory.Plus.homologyFunctor _ q
local notation "U" X => etaleModuleForgetAb.{0,0} Λ X

/-- Transcendence degree of the residue field at a point over k, with the
algebra structure induced by the specified structure morphism. -/
abbrev residueTrdeg {X : Scheme.{0}} (g : X ⟶ Spec (.of k)) (x : X) : Cardinal :=
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation x).hom.toAlgebra
  Algebra.trdeg k (X.residueField x)

/-- The upper perverse support condition with bound b: a nonzero ordinary
degree-i stalk can only lie over a point of dimension at most b-i. -/
@[expose] def etaleUpperSupport {X : Scheme.{0}} (g : X ⟶ Spec (.of k))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) (b : ℤ) : Prop :=
  ∀ (i : ℤ) (s : GeometricPoint X) (n : ℕ), n ≤ residueTrdeg k g (s.hom default) → b < i + n →
    IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj ((H i).obj M)))

variable {X Y : Scheme.{0}} (gX : X ⟶ Spec (.of k)) (gY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType gX] [LocallyOfFiniteType gY] (f : X ⟶ Y) [IsAffineHom f]
    (fg : f ≫ gY = gX) [Finite Λ]

include fg in
private theorem slice_stalk {M : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)} {b : ℤ}
    (upper : etaleUpperSupport k Λ gX M b) (q : ℤ) (d : ℕ) (s : GeometricPoint Y) (n : ℕ)
    (hn : n ≤ residueTrdeg k gY (s.hom default)) (high : b < (q+d)+n) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((U Y).obj
      (((etaleModuleDirectImage.{0,0} Λ f).rightDerived d).obj ((H q).obj M)))) := by
  let A := (U X).obj ((H q).obj M)
  let R := (etaleAbelianDirectImage.{0,1} f).rightDerived d
  let T := smallEtaleStalkAb s.hom
  refine IsZero.of_iso (show IsZero (T.obj (R.obj A)) from ?_) (T.mapIso (etaleModuleForgetRightDerivedDirectImageIso Λ f _ d))
  by_cases qb : b < q
  · have z : IsZero A := isZero_of_forall_isZero_smallEtaleStalkAb A fun t ↦
      upper q t 0 (by simp) (by simpa using qb)
    exact T.map_isZero (R.map_isZero z)
  let a := (b-q).toNat
  have bound : smallEtaleSupport A ⊆ Scheme.trdegLESet k gX a := by
    rintro x ⟨t,rfl,h⟩
    change residueTrdeg k gX (t.hom default) ≤ a
    by_contra hgt
    have hn' := Cardinal.natCast_add_one_le_iff.mpr (lt_of_not_ge hgt)
    exact h (upper q t (a+1) (by exact_mod_cast hn') (by dsimp [a]; omega))
  have tors := torsionSheafProperty_etaleModuleForget_obj_of_nsmul_eq_zero Λ (Nat.card Λ)
    Nat.card_pos (by rw [← nsmul_one]; exact card_nsmul_eq_zero') ((H q).obj M)
  by_contra nonzero
  have h := smallEtaleSupport_rightDerived_etaleAbelianDirectImage_subset k gX gY f fg a A tors bound d
    (show s.hom default ∈ smallEtaleSupport (R.obj A) from ⟨s,rfl,nonzero⟩)
  change residueTrdeg k gY (s.hom default) + d ≤ a at h
  have nd : n+d ≤ a := by exact_mod_cast (add_le_add hn (le_refl (d:Cardinal))).trans h
  dsimp [a] at nd
  omega

include fg in
/-- Affine direct image on D⁺ preserves the upper perverse support inequalities
of every bounded complex of finite-ring étale modules. -/
theorem affineDirectImage_upperSupport (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ X))
    (l b : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h)) (upper : etaleUpperSupport k Λ gX M b) :
    etaleUpperSupport k Λ gY ((etaleModuleDerivedDirectImage.{0,0} Λ f).obj M) b := by
  intro i s n hn high
  let T := (U Y) ⋙ smallEtaleStalkAb s.hom
  let F := etaleModuleDerivedDirectImage.{0,0} Λ f
  let G := (F ⋙ T.mapDerivedCategoryPlus) ⋙ DerivedCategory.Plus.ι
  let e (A : DerivedCategory.Plus (EtaleModules.{0,0} Λ Y)) (v : ℤ) :=
    (StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso T v).app (DerivedCategory.Plus.ι.obj A)
  refine IsZero.of_iso ?_ (e (F.obj M) i).symm
  apply Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded G i l h M lo hi
  intro q _ _
  let N := (H q).obj M
  let N₀ := (DerivedCategory.Plus.singleFunctor _ 0).obj N
  let singleShift := ((DerivedCategory.Plus.singleFunctors (EtaleModules.{0,0} Λ X)).shiftIso (-q) q 0 (by omega)).app N
  let shift : (H i).obj (F.obj ((DerivedCategory.Plus.singleFunctor _ q).obj N)) ≅
      (H (i-q)).obj (F.obj N₀) := (H i).mapIso (F.mapIso singleShift.symm ≪≫ (F.commShiftIso (-q)).app N₀) ≪≫
    ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ Y) 0).shiftIso (-q) i (i-q) (by omega)).app _
  let cmp := e (F.obj ((DerivedCategory.Plus.singleFunctor _ q).obj N)) i ≪≫ T.mapIso shift
  apply IsZero.of_iso _ cmp
  by_cases neg : i-q < 0
  · have : (F.obj N₀).IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj _ N₀ 0
    exact T.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 _ neg)
  let d := (i-q).toNat
  have deq : (d:ℤ) = i-q := by dsimp [d]; omega
  have z := slice_stalk k Λ gX gY f fg upper q d s n hn (by omega)
  have v := T.mapIso ((Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{0,0} Λ f) d).app N)
  have zd : IsZero (T.obj ((H (d:ℤ)).obj (F.obj N₀))) := z.of_iso v.symm
  rwa [deq] at zd
/-- The affine star bound on the frequency projection of the vector pairing.
The input lives on the actual fibre product used by the Fourier integral. -/
theorem vectorProjection_upperSupport (m : ℕ)
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (pullback (fourierVectorBase k m) (fourierVectorBase k m))))
    (l b : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h))
    (upper : etaleUpperSupport k Λ (pullback.snd (fourierVectorBase k m) (fourierVectorBase k m) ≫
      fourierVectorBase k m) M b) :
    etaleUpperSupport k Λ (fourierVectorBase k m)
      ((etaleModuleDerivedDirectImage.{0,0} Λ (pullback.snd (fourierVectorBase k m) (fourierVectorBase k m))).obj M) b := by
  let p := fourierVectorBase k m
  let sq := IsPullback.of_hasPullback p p
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (pullback.snd p p) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsAffineHom (pullback.snd p p) := MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance
  exact affineDirectImage_upperSupport k Λ _ p _ rfl M l b h lo hi upper

end DimensionGrowth.Fourier
